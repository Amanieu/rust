//@ add-minicore
//@ assembly-output: emit-asm
//@ compile-flags: --target csky-unknown-linux-gnuabiv2hf -Ctarget-feature=+fpuv2_sf -Zmerge-functions=disabled
//@ needs-llvm-components: csky

#![feature(no_core, asm_experimental_arch, asm_const_ptr, asm_nonnull_inputs)]
#![crate_type = "rlib"]
#![no_core]
#![allow(non_camel_case_types)]

extern crate minicore;
use minicore::*;

type ptr = *mut u8;
type nonnull = NonNull<u8>;

extern "C" {
    fn extern_func();
    static extern_static: u8;
}

// CHECK-LABEL: sym_fn:
// CHECK: #APP
// CHECK: bsr extern_func
// CHECK: #NO_APP
#[no_mangle]
pub unsafe fn sym_fn() {
    asm!("bsr {}", sym extern_func);
}

// CHECK-LABEL: sym_static:
// CHECK: #APP
// CHECK: grs a0, extern_static
// CHECK: #NO_APP
#[no_mangle]
pub unsafe fn sym_static() {
    asm!("grs a0, {}", sym extern_static, out("a0") _);
}

// CHECK-LABEL: const_ptr:
// CHECK: #APP
// CHECK: grs a0, {{.*}}__unnamed{{.*}}
// CHECK: #NO_APP
#[no_mangle]
pub unsafe fn const_ptr() {
    asm!("grs a0, {}", const &1u8, out("a0") _);
}

macro_rules! check_general_reg {
    ($func:ident $ty:ident $class:ident $mov:literal) => {
        check_general_reg!($func $ty:$ty $class $mov);
    };
    ($func:ident $in_ty:ident:$out_ty:ident $class:ident $mov:literal) => {
        #[no_mangle]
        pub unsafe fn $func(x: $in_ty) -> $out_ty {
            let _uninit: MaybeUninit<$out_ty>;
            asm!(
                concat!($mov, " {}, {}"),
                out($class) _uninit,
                in($class) MaybeUninit::<$in_ty>::uninit()
            );
            let y;
            asm!(concat!($mov, " {}, {}"), out($class) y, in($class) x);
            y
        }
    };
}

// CHECK-LABEL: reg_i8:
// CHECK: #APP
// CHECK: mov16 {{[a-z0-9]+}}, {{[a-z0-9]+}}
// CHECK: #NO_APP
check_general_reg!(reg_i8 i8 reg "mov16");

// CHECK-LABEL: reg_i16:
// CHECK: #APP
// CHECK: mov16 {{[a-z0-9]+}}, {{[a-z0-9]+}}
// CHECK: #NO_APP
check_general_reg!(reg_i16 i16 reg "mov16");

// CHECK-LABEL: reg_i32:
// CHECK: #APP
// CHECK: mov16 {{[a-z0-9]+}}, {{[a-z0-9]+}}
// CHECK: #NO_APP
check_general_reg!(reg_i32 i32 reg "mov16");

// CHECK-LABEL: reg_ptr:
// CHECK: #APP
// CHECK: mov16 {{[a-z0-9]+}}, {{[a-z0-9]+}}
// CHECK: #NO_APP
check_general_reg!(reg_ptr ptr reg "mov16");

// CHECK-LABEL: reg_nonnull:
// CHECK: #APP
// CHECK: mov16 {{[a-z0-9]+}}, {{[a-z0-9]+}}
// CHECK: #NO_APP
check_general_reg!(reg_nonnull nonnull:ptr reg "mov16");

// CHECK-LABEL: freg_f32:
// CHECK: #APP
// CHECK: fmovs vr{{[0-9]+}}, vr{{[0-9]+}}
// CHECK: #NO_APP
check_general_reg!(freg_f32 f32 freg "fmovs");

macro_rules! check_explicit_reg {
    ($func:ident $ty:ident $reg:tt $mov:literal) => {
        check_explicit_reg!($func $ty:$ty $reg $mov);
    };
    ($func:ident $in_ty:ident:$out_ty:ident $reg:tt $mov:literal) => {
        #[no_mangle]
        pub unsafe fn $func(x: $in_ty) -> $out_ty {
            let _uninit: MaybeUninit<$out_ty>;
            asm!(
                concat!($mov, " ", $reg, ", ", $reg),
                lateout($reg) _uninit,
                in($reg) MaybeUninit::<$in_ty>::uninit()
            );
            let y;
            asm!(concat!($mov, " ", $reg, ", ", $reg), lateout($reg) y, in($reg) x);
            y
        }
    };
}

// LLVM prints `mov16 a0, a0` as `nop`.
// CHECK-LABEL: a0_i8:
// CHECK: #APP
// CHECK: nop
// CHECK: #NO_APP
check_explicit_reg!(a0_i8 i8 "a0" "mov16");

// CHECK-LABEL: a0_i16:
// CHECK: #APP
// CHECK: nop
// CHECK: #NO_APP
check_explicit_reg!(a0_i16 i16 "a0" "mov16");

// CHECK-LABEL: a0_i32:
// CHECK: #APP
// CHECK: nop
// CHECK: #NO_APP
check_explicit_reg!(a0_i32 i32 "a0" "mov16");

// CHECK-LABEL: a0_ptr:
// CHECK: #APP
// CHECK: nop
// CHECK: #NO_APP
check_explicit_reg!(a0_ptr ptr "a0" "mov16");

// CHECK-LABEL: a0_nonnull:
// CHECK: #APP
// CHECK: nop
// CHECK: #NO_APP
check_explicit_reg!(a0_nonnull nonnull:ptr "a0" "mov16");

// CHECK-LABEL: vr0_f32:
// CHECK: #APP
// CHECK: fmovs vr0, vr0
// CHECK: #NO_APP
check_explicit_reg!(vr0_f32 f32 "vr0" "fmovs");
