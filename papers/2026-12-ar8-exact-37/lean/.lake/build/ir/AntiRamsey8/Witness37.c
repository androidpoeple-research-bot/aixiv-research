// Lean compiler output
// Module: AntiRamsey8.Witness37
// Imports: public import Init public meta import Init public import AntiRamsey8.Obstructions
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
lean_object* lp_AntiRamsey8_AntiRamsey8_popcount8(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
lean_object* lp_AntiRamsey8_AntiRamsey8_canon8(lean_object*);
extern lean_object* lp_AntiRamsey8_AntiRamsey8_s4CanonList;
lean_object* lean_nat_add(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_AntiRamsey8_AntiRamsey8_listIdxOf(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_AntiRamsey8_AntiRamsey8_listIdxOf___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_AntiRamsey8_AntiRamsey8_f37(lean_object*);
LEAN_EXPORT lean_object* lp_AntiRamsey8_AntiRamsey8_f37___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_AntiRamsey8___private_AntiRamsey8_Witness37_0__AntiRamsey8_listIdxOf_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_AntiRamsey8___private_AntiRamsey8_Witness37_0__AntiRamsey8_listIdxOf_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_AntiRamsey8_AntiRamsey8_listIdxOf(lean_object* v_x_1_, lean_object* v_x_2_){
_start:
{
if (lean_obj_tag(v_x_2_) == 0)
{
lean_object* v___x_3_; 
v___x_3_ = lean_unsigned_to_nat(0u);
return v___x_3_;
}
else
{
lean_object* v_head_4_; lean_object* v_tail_5_; uint8_t v___x_6_; 
v_head_4_ = lean_ctor_get(v_x_2_, 0);
v_tail_5_ = lean_ctor_get(v_x_2_, 1);
v___x_6_ = lean_nat_dec_eq(v_x_1_, v_head_4_);
if (v___x_6_ == 0)
{
lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; 
v___x_7_ = lean_unsigned_to_nat(1u);
v___x_8_ = lp_AntiRamsey8_AntiRamsey8_listIdxOf(v_x_1_, v_tail_5_);
v___x_9_ = lean_nat_add(v___x_7_, v___x_8_);
lean_dec(v___x_8_);
return v___x_9_;
}
else
{
lean_object* v___x_10_; 
v___x_10_ = lean_unsigned_to_nat(0u);
return v___x_10_;
}
}
}
}
LEAN_EXPORT lean_object* lp_AntiRamsey8_AntiRamsey8_listIdxOf___boxed(lean_object* v_x_11_, lean_object* v_x_12_){
_start:
{
lean_object* v_res_13_; 
v_res_13_ = lp_AntiRamsey8_AntiRamsey8_listIdxOf(v_x_11_, v_x_12_);
lean_dec(v_x_12_);
lean_dec(v_x_11_);
return v_res_13_;
}
}
LEAN_EXPORT lean_object* lp_AntiRamsey8_AntiRamsey8_f37(lean_object* v_s_14_){
_start:
{
lean_object* v_sz_15_; lean_object* v___x_16_; uint8_t v___x_17_; 
v_sz_15_ = lp_AntiRamsey8_AntiRamsey8_popcount8(v_s_14_);
v___x_16_ = lean_unsigned_to_nat(4u);
v___x_17_ = lean_nat_dec_eq(v_sz_15_, v___x_16_);
if (v___x_17_ == 0)
{
lean_object* v___x_18_; lean_object* v___x_19_; uint8_t v___x_20_; 
v___x_18_ = lean_nat_mod(v_sz_15_, v___x_16_);
lean_dec(v_sz_15_);
v___x_19_ = lean_unsigned_to_nat(2u);
v___x_20_ = lean_nat_dec_eq(v___x_18_, v___x_19_);
lean_dec(v___x_18_);
if (v___x_20_ == 0)
{
lean_object* v___x_21_; 
v___x_21_ = lean_unsigned_to_nat(0u);
return v___x_21_;
}
else
{
lean_object* v___x_22_; 
v___x_22_ = lean_unsigned_to_nat(1u);
return v___x_22_;
}
}
else
{
lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v___x_26_; lean_object* v___x_27_; 
lean_dec(v_sz_15_);
v___x_23_ = lean_unsigned_to_nat(2u);
v___x_24_ = lp_AntiRamsey8_AntiRamsey8_canon8(v_s_14_);
v___x_25_ = lp_AntiRamsey8_AntiRamsey8_s4CanonList;
v___x_26_ = lp_AntiRamsey8_AntiRamsey8_listIdxOf(v___x_24_, v___x_25_);
lean_dec(v___x_24_);
v___x_27_ = lean_nat_add(v___x_23_, v___x_26_);
lean_dec(v___x_26_);
return v___x_27_;
}
}
}
LEAN_EXPORT lean_object* lp_AntiRamsey8_AntiRamsey8_f37___boxed(lean_object* v_s_28_){
_start:
{
lean_object* v_res_29_; 
v_res_29_ = lp_AntiRamsey8_AntiRamsey8_f37(v_s_28_);
lean_dec(v_s_28_);
return v_res_29_;
}
}
LEAN_EXPORT lean_object* lp_AntiRamsey8___private_AntiRamsey8_Witness37_0__AntiRamsey8_listIdxOf_match__1_splitter___redArg(lean_object* v_x_30_, lean_object* v_h__1_31_, lean_object* v_h__2_32_){
_start:
{
if (lean_obj_tag(v_x_30_) == 0)
{
lean_object* v___x_33_; lean_object* v___x_34_; 
lean_dec(v_h__2_32_);
v___x_33_ = lean_box(0);
v___x_34_ = lean_apply_1(v_h__1_31_, v___x_33_);
return v___x_34_;
}
else
{
lean_object* v_head_35_; lean_object* v_tail_36_; lean_object* v___x_37_; 
lean_dec(v_h__1_31_);
v_head_35_ = lean_ctor_get(v_x_30_, 0);
lean_inc(v_head_35_);
v_tail_36_ = lean_ctor_get(v_x_30_, 1);
lean_inc(v_tail_36_);
lean_dec_ref_known(v_x_30_, 2);
v___x_37_ = lean_apply_2(v_h__2_32_, v_head_35_, v_tail_36_);
return v___x_37_;
}
}
}
LEAN_EXPORT lean_object* lp_AntiRamsey8___private_AntiRamsey8_Witness37_0__AntiRamsey8_listIdxOf_match__1_splitter(lean_object* v_motive_38_, lean_object* v_x_39_, lean_object* v_h__1_40_, lean_object* v_h__2_41_){
_start:
{
if (lean_obj_tag(v_x_39_) == 0)
{
lean_object* v___x_42_; lean_object* v___x_43_; 
lean_dec(v_h__2_41_);
v___x_42_ = lean_box(0);
v___x_43_ = lean_apply_1(v_h__1_40_, v___x_42_);
return v___x_43_;
}
else
{
lean_object* v_head_44_; lean_object* v_tail_45_; lean_object* v___x_46_; 
lean_dec(v_h__1_40_);
v_head_44_ = lean_ctor_get(v_x_39_, 0);
lean_inc(v_head_44_);
v_tail_45_ = lean_ctor_get(v_x_39_, 1);
lean_inc(v_tail_45_);
lean_dec_ref_known(v_x_39_, 2);
v___x_46_ = lean_apply_2(v_h__2_41_, v_head_44_, v_tail_45_);
return v___x_46_;
}
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_AntiRamsey8_AntiRamsey8_Obstructions(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_AntiRamsey8_AntiRamsey8_Witness37(uint8_t builtin) {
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
res = initialize_AntiRamsey8_AntiRamsey8_Obstructions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
