// Lean compiler output
// Module: AntiRamsey8.Basic
// Imports: public import Init public meta import Init
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_AntiRamsey8_AntiRamsey8_popcount8(lean_object*);
LEAN_EXPORT lean_object* lp_AntiRamsey8_AntiRamsey8_popcount8___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_AntiRamsey8_AntiRamsey8_popcountK(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_AntiRamsey8_AntiRamsey8_popcountK___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_AntiRamsey8___private_AntiRamsey8_Basic_0__AntiRamsey8_popcountK_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_AntiRamsey8___private_AntiRamsey8_Basic_0__AntiRamsey8_popcountK_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_AntiRamsey8___private_AntiRamsey8_Basic_0__AntiRamsey8_popcountK_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_AntiRamsey8___private_AntiRamsey8_Basic_0__AntiRamsey8_popcountK_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_AntiRamsey8_AntiRamsey8_canon8(lean_object*);
LEAN_EXPORT lean_object* lp_AntiRamsey8_AntiRamsey8_canon8___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_AntiRamsey8_AntiRamsey8_canonSize8(lean_object*);
LEAN_EXPORT lean_object* lp_AntiRamsey8_AntiRamsey8_canonSize8___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_AntiRamsey8_AntiRamsey8_popcount8(lean_object* v_n_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; lean_object* v___x_15_; lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v___x_26_; lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; 
v___x_2_ = lean_unsigned_to_nat(2u);
v___x_3_ = lean_nat_mod(v_n_1_, v___x_2_);
v___x_4_ = lean_unsigned_to_nat(1u);
v___x_5_ = lean_nat_shiftr(v_n_1_, v___x_4_);
v___x_6_ = lean_nat_mod(v___x_5_, v___x_2_);
lean_dec(v___x_5_);
v___x_7_ = lean_nat_add(v___x_3_, v___x_6_);
lean_dec(v___x_6_);
lean_dec(v___x_3_);
v___x_8_ = lean_nat_shiftr(v_n_1_, v___x_2_);
v___x_9_ = lean_nat_mod(v___x_8_, v___x_2_);
lean_dec(v___x_8_);
v___x_10_ = lean_nat_add(v___x_7_, v___x_9_);
lean_dec(v___x_9_);
lean_dec(v___x_7_);
v___x_11_ = lean_unsigned_to_nat(3u);
v___x_12_ = lean_nat_shiftr(v_n_1_, v___x_11_);
v___x_13_ = lean_nat_mod(v___x_12_, v___x_2_);
lean_dec(v___x_12_);
v___x_14_ = lean_nat_add(v___x_10_, v___x_13_);
lean_dec(v___x_13_);
lean_dec(v___x_10_);
v___x_15_ = lean_unsigned_to_nat(4u);
v___x_16_ = lean_nat_shiftr(v_n_1_, v___x_15_);
v___x_17_ = lean_nat_mod(v___x_16_, v___x_2_);
lean_dec(v___x_16_);
v___x_18_ = lean_nat_add(v___x_14_, v___x_17_);
lean_dec(v___x_17_);
lean_dec(v___x_14_);
v___x_19_ = lean_unsigned_to_nat(5u);
v___x_20_ = lean_nat_shiftr(v_n_1_, v___x_19_);
v___x_21_ = lean_nat_mod(v___x_20_, v___x_2_);
lean_dec(v___x_20_);
v___x_22_ = lean_nat_add(v___x_18_, v___x_21_);
lean_dec(v___x_21_);
lean_dec(v___x_18_);
v___x_23_ = lean_unsigned_to_nat(6u);
v___x_24_ = lean_nat_shiftr(v_n_1_, v___x_23_);
v___x_25_ = lean_nat_mod(v___x_24_, v___x_2_);
lean_dec(v___x_24_);
v___x_26_ = lean_nat_add(v___x_22_, v___x_25_);
lean_dec(v___x_25_);
lean_dec(v___x_22_);
v___x_27_ = lean_unsigned_to_nat(7u);
v___x_28_ = lean_nat_shiftr(v_n_1_, v___x_27_);
v___x_29_ = lean_nat_mod(v___x_28_, v___x_2_);
lean_dec(v___x_28_);
v___x_30_ = lean_nat_add(v___x_26_, v___x_29_);
lean_dec(v___x_29_);
lean_dec(v___x_26_);
return v___x_30_;
}
}
LEAN_EXPORT lean_object* lp_AntiRamsey8_AntiRamsey8_popcount8___boxed(lean_object* v_n_31_){
_start:
{
lean_object* v_res_32_; 
v_res_32_ = lp_AntiRamsey8_AntiRamsey8_popcount8(v_n_31_);
lean_dec(v_n_31_);
return v_res_32_;
}
}
LEAN_EXPORT lean_object* lp_AntiRamsey8_AntiRamsey8_popcountK(lean_object* v_x_33_, lean_object* v_x_34_){
_start:
{
lean_object* v_zero_35_; uint8_t v_isZero_36_; 
v_zero_35_ = lean_unsigned_to_nat(0u);
v_isZero_36_ = lean_nat_dec_eq(v_x_33_, v_zero_35_);
if (v_isZero_36_ == 1)
{
return v_zero_35_;
}
else
{
lean_object* v_one_37_; lean_object* v_n_38_; lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; 
v_one_37_ = lean_unsigned_to_nat(1u);
v_n_38_ = lean_nat_sub(v_x_33_, v_one_37_);
v___x_39_ = lean_unsigned_to_nat(2u);
v___x_40_ = lean_nat_mod(v_x_34_, v___x_39_);
v___x_41_ = lean_nat_shiftr(v_x_34_, v_one_37_);
v___x_42_ = lp_AntiRamsey8_AntiRamsey8_popcountK(v_n_38_, v___x_41_);
lean_dec(v___x_41_);
lean_dec(v_n_38_);
v___x_43_ = lean_nat_add(v___x_40_, v___x_42_);
lean_dec(v___x_42_);
lean_dec(v___x_40_);
return v___x_43_;
}
}
}
LEAN_EXPORT lean_object* lp_AntiRamsey8_AntiRamsey8_popcountK___boxed(lean_object* v_x_44_, lean_object* v_x_45_){
_start:
{
lean_object* v_res_46_; 
v_res_46_ = lp_AntiRamsey8_AntiRamsey8_popcountK(v_x_44_, v_x_45_);
lean_dec(v_x_45_);
lean_dec(v_x_44_);
return v_res_46_;
}
}
LEAN_EXPORT lean_object* lp_AntiRamsey8___private_AntiRamsey8_Basic_0__AntiRamsey8_popcountK_match__1_splitter___redArg(lean_object* v_x_47_, lean_object* v_x_48_, lean_object* v_h__1_49_, lean_object* v_h__2_50_){
_start:
{
lean_object* v_zero_51_; uint8_t v_isZero_52_; 
v_zero_51_ = lean_unsigned_to_nat(0u);
v_isZero_52_ = lean_nat_dec_eq(v_x_47_, v_zero_51_);
if (v_isZero_52_ == 1)
{
lean_object* v___x_53_; 
lean_dec(v_h__2_50_);
v___x_53_ = lean_apply_1(v_h__1_49_, v_x_48_);
return v___x_53_;
}
else
{
lean_object* v_one_54_; lean_object* v_n_55_; lean_object* v___x_56_; 
lean_dec(v_h__1_49_);
v_one_54_ = lean_unsigned_to_nat(1u);
v_n_55_ = lean_nat_sub(v_x_47_, v_one_54_);
v___x_56_ = lean_apply_2(v_h__2_50_, v_n_55_, v_x_48_);
return v___x_56_;
}
}
}
LEAN_EXPORT lean_object* lp_AntiRamsey8___private_AntiRamsey8_Basic_0__AntiRamsey8_popcountK_match__1_splitter___redArg___boxed(lean_object* v_x_57_, lean_object* v_x_58_, lean_object* v_h__1_59_, lean_object* v_h__2_60_){
_start:
{
lean_object* v_res_61_; 
v_res_61_ = lp_AntiRamsey8___private_AntiRamsey8_Basic_0__AntiRamsey8_popcountK_match__1_splitter___redArg(v_x_57_, v_x_58_, v_h__1_59_, v_h__2_60_);
lean_dec(v_x_57_);
return v_res_61_;
}
}
LEAN_EXPORT lean_object* lp_AntiRamsey8___private_AntiRamsey8_Basic_0__AntiRamsey8_popcountK_match__1_splitter(lean_object* v_motive_62_, lean_object* v_x_63_, lean_object* v_x_64_, lean_object* v_h__1_65_, lean_object* v_h__2_66_){
_start:
{
lean_object* v_zero_67_; uint8_t v_isZero_68_; 
v_zero_67_ = lean_unsigned_to_nat(0u);
v_isZero_68_ = lean_nat_dec_eq(v_x_63_, v_zero_67_);
if (v_isZero_68_ == 1)
{
lean_object* v___x_69_; 
lean_dec(v_h__2_66_);
v___x_69_ = lean_apply_1(v_h__1_65_, v_x_64_);
return v___x_69_;
}
else
{
lean_object* v_one_70_; lean_object* v_n_71_; lean_object* v___x_72_; 
lean_dec(v_h__1_65_);
v_one_70_ = lean_unsigned_to_nat(1u);
v_n_71_ = lean_nat_sub(v_x_63_, v_one_70_);
v___x_72_ = lean_apply_2(v_h__2_66_, v_n_71_, v_x_64_);
return v___x_72_;
}
}
}
LEAN_EXPORT lean_object* lp_AntiRamsey8___private_AntiRamsey8_Basic_0__AntiRamsey8_popcountK_match__1_splitter___boxed(lean_object* v_motive_73_, lean_object* v_x_74_, lean_object* v_x_75_, lean_object* v_h__1_76_, lean_object* v_h__2_77_){
_start:
{
lean_object* v_res_78_; 
v_res_78_ = lp_AntiRamsey8___private_AntiRamsey8_Basic_0__AntiRamsey8_popcountK_match__1_splitter(v_motive_73_, v_x_74_, v_x_75_, v_h__1_76_, v_h__2_77_);
lean_dec(v_x_74_);
return v_res_78_;
}
}
LEAN_EXPORT lean_object* lp_AntiRamsey8_AntiRamsey8_canon8(lean_object* v_s_79_){
_start:
{
lean_object* v___x_80_; uint8_t v___x_81_; 
v___x_80_ = lean_unsigned_to_nat(128u);
v___x_81_ = lean_nat_dec_lt(v_s_79_, v___x_80_);
if (v___x_81_ == 0)
{
lean_object* v___x_82_; lean_object* v___x_83_; 
v___x_82_ = lean_unsigned_to_nat(255u);
v___x_83_ = lean_nat_sub(v___x_82_, v_s_79_);
return v___x_83_;
}
else
{
lean_inc(v_s_79_);
return v_s_79_;
}
}
}
LEAN_EXPORT lean_object* lp_AntiRamsey8_AntiRamsey8_canon8___boxed(lean_object* v_s_84_){
_start:
{
lean_object* v_res_85_; 
v_res_85_ = lp_AntiRamsey8_AntiRamsey8_canon8(v_s_84_);
lean_dec(v_s_84_);
return v_res_85_;
}
}
LEAN_EXPORT lean_object* lp_AntiRamsey8_AntiRamsey8_canonSize8(lean_object* v_s_86_){
_start:
{
lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; uint8_t v___x_90_; 
v___x_87_ = lp_AntiRamsey8_AntiRamsey8_popcount8(v_s_86_);
v___x_88_ = lean_unsigned_to_nat(8u);
v___x_89_ = lean_nat_sub(v___x_88_, v___x_87_);
v___x_90_ = lean_nat_dec_le(v___x_87_, v___x_89_);
if (v___x_90_ == 0)
{
lean_dec(v___x_87_);
return v___x_89_;
}
else
{
lean_dec(v___x_89_);
return v___x_87_;
}
}
}
LEAN_EXPORT lean_object* lp_AntiRamsey8_AntiRamsey8_canonSize8___boxed(lean_object* v_s_91_){
_start:
{
lean_object* v_res_92_; 
v_res_92_ = lp_AntiRamsey8_AntiRamsey8_canonSize8(v_s_91_);
lean_dec(v_s_91_);
return v_res_92_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_AntiRamsey8_AntiRamsey8_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
lean_initialize_runtime_module();
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
