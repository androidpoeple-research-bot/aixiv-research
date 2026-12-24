// Lean compiler output
// Module: AntiRamsey8.Obstructions
// Imports: public import Init public meta import Init public import AntiRamsey8.Basic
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
lean_object* l_List_range(lean_object*);
lean_object* lean_nat_land(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* lp_AntiRamsey8_AntiRamsey8_popcount8(lean_object*);
LEAN_EXPORT lean_object* lp_AntiRamsey8_List_filterTR_loop___at___00AntiRamsey8_s3List_spec__0(lean_object*, lean_object*);
static lean_once_cell_t lp_AntiRamsey8_AntiRamsey8_s3List___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_AntiRamsey8_AntiRamsey8_s3List___closed__0;
static lean_once_cell_t lp_AntiRamsey8_AntiRamsey8_s3List___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_AntiRamsey8_AntiRamsey8_s3List___closed__1;
LEAN_EXPORT lean_object* lp_AntiRamsey8_AntiRamsey8_s3List;
LEAN_EXPORT lean_object* lp_AntiRamsey8_List_filterTR_loop___at___00AntiRamsey8_s4CanonList_spec__0(lean_object*, lean_object*);
static lean_once_cell_t lp_AntiRamsey8_AntiRamsey8_s4CanonList___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_AntiRamsey8_AntiRamsey8_s4CanonList___closed__0;
static lean_once_cell_t lp_AntiRamsey8_AntiRamsey8_s4CanonList___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_AntiRamsey8_AntiRamsey8_s4CanonList___closed__1;
LEAN_EXPORT lean_object* lp_AntiRamsey8_AntiRamsey8_s4CanonList;
LEAN_EXPORT uint8_t lp_AntiRamsey8_AntiRamsey8_forbids34(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_AntiRamsey8_AntiRamsey8_forbids34___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_AntiRamsey8___private_AntiRamsey8_Obstructions_0__List_filter_match__1_splitter___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_AntiRamsey8___private_AntiRamsey8_Obstructions_0__List_filter_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_AntiRamsey8___private_AntiRamsey8_Obstructions_0__List_filter_match__1_splitter(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_AntiRamsey8___private_AntiRamsey8_Obstructions_0__List_filter_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_AntiRamsey8_List_filterTR_loop___at___00AntiRamsey8_s3List_spec__0(lean_object* v_a_1_, lean_object* v_a_2_){
_start:
{
if (lean_obj_tag(v_a_1_) == 0)
{
lean_object* v___x_3_; 
v___x_3_ = l_List_reverse___redArg(v_a_2_);
return v___x_3_;
}
else
{
lean_object* v_head_4_; lean_object* v_tail_5_; lean_object* v___x_7_; uint8_t v_isShared_8_; uint8_t v_isSharedCheck_17_; 
v_head_4_ = lean_ctor_get(v_a_1_, 0);
v_tail_5_ = lean_ctor_get(v_a_1_, 1);
v_isSharedCheck_17_ = !lean_is_exclusive(v_a_1_);
if (v_isSharedCheck_17_ == 0)
{
v___x_7_ = v_a_1_;
v_isShared_8_ = v_isSharedCheck_17_;
goto v_resetjp_6_;
}
else
{
lean_inc(v_tail_5_);
lean_inc(v_head_4_);
lean_dec(v_a_1_);
v___x_7_ = lean_box(0);
v_isShared_8_ = v_isSharedCheck_17_;
goto v_resetjp_6_;
}
v_resetjp_6_:
{
lean_object* v___x_9_; lean_object* v___x_10_; uint8_t v___x_11_; 
v___x_9_ = lp_AntiRamsey8_AntiRamsey8_popcount8(v_head_4_);
v___x_10_ = lean_unsigned_to_nat(3u);
v___x_11_ = lean_nat_dec_eq(v___x_9_, v___x_10_);
lean_dec(v___x_9_);
if (v___x_11_ == 0)
{
lean_del_object(v___x_7_);
lean_dec(v_head_4_);
v_a_1_ = v_tail_5_;
goto _start;
}
else
{
lean_object* v___x_14_; 
if (v_isShared_8_ == 0)
{
lean_ctor_set(v___x_7_, 1, v_a_2_);
v___x_14_ = v___x_7_;
goto v_reusejp_13_;
}
else
{
lean_object* v_reuseFailAlloc_16_; 
v_reuseFailAlloc_16_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_16_, 0, v_head_4_);
lean_ctor_set(v_reuseFailAlloc_16_, 1, v_a_2_);
v___x_14_ = v_reuseFailAlloc_16_;
goto v_reusejp_13_;
}
v_reusejp_13_:
{
v_a_1_ = v_tail_5_;
v_a_2_ = v___x_14_;
goto _start;
}
}
}
}
}
}
static lean_object* _init_lp_AntiRamsey8_AntiRamsey8_s3List___closed__0(void){
_start:
{
lean_object* v___x_18_; lean_object* v___x_19_; 
v___x_18_ = lean_unsigned_to_nat(256u);
v___x_19_ = l_List_range(v___x_18_);
return v___x_19_;
}
}
static lean_object* _init_lp_AntiRamsey8_AntiRamsey8_s3List___closed__1(void){
_start:
{
lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; 
v___x_20_ = lean_box(0);
v___x_21_ = lean_obj_once(&lp_AntiRamsey8_AntiRamsey8_s3List___closed__0, &lp_AntiRamsey8_AntiRamsey8_s3List___closed__0_once, _init_lp_AntiRamsey8_AntiRamsey8_s3List___closed__0);
v___x_22_ = lp_AntiRamsey8_List_filterTR_loop___at___00AntiRamsey8_s3List_spec__0(v___x_21_, v___x_20_);
return v___x_22_;
}
}
static lean_object* _init_lp_AntiRamsey8_AntiRamsey8_s3List(void){
_start:
{
lean_object* v___x_23_; 
v___x_23_ = lean_obj_once(&lp_AntiRamsey8_AntiRamsey8_s3List___closed__1, &lp_AntiRamsey8_AntiRamsey8_s3List___closed__1_once, _init_lp_AntiRamsey8_AntiRamsey8_s3List___closed__1);
return v___x_23_;
}
}
LEAN_EXPORT lean_object* lp_AntiRamsey8_List_filterTR_loop___at___00AntiRamsey8_s4CanonList_spec__0(lean_object* v_a_24_, lean_object* v_a_25_){
_start:
{
if (lean_obj_tag(v_a_24_) == 0)
{
lean_object* v___x_26_; 
v___x_26_ = l_List_reverse___redArg(v_a_25_);
return v___x_26_;
}
else
{
lean_object* v_head_27_; lean_object* v_tail_28_; lean_object* v___x_30_; uint8_t v_isShared_31_; uint8_t v_isSharedCheck_40_; 
v_head_27_ = lean_ctor_get(v_a_24_, 0);
v_tail_28_ = lean_ctor_get(v_a_24_, 1);
v_isSharedCheck_40_ = !lean_is_exclusive(v_a_24_);
if (v_isSharedCheck_40_ == 0)
{
v___x_30_ = v_a_24_;
v_isShared_31_ = v_isSharedCheck_40_;
goto v_resetjp_29_;
}
else
{
lean_inc(v_tail_28_);
lean_inc(v_head_27_);
lean_dec(v_a_24_);
v___x_30_ = lean_box(0);
v_isShared_31_ = v_isSharedCheck_40_;
goto v_resetjp_29_;
}
v_resetjp_29_:
{
lean_object* v___x_32_; lean_object* v___x_33_; uint8_t v___x_34_; 
v___x_32_ = lp_AntiRamsey8_AntiRamsey8_popcount8(v_head_27_);
v___x_33_ = lean_unsigned_to_nat(4u);
v___x_34_ = lean_nat_dec_eq(v___x_32_, v___x_33_);
lean_dec(v___x_32_);
if (v___x_34_ == 0)
{
lean_del_object(v___x_30_);
lean_dec(v_head_27_);
v_a_24_ = v_tail_28_;
goto _start;
}
else
{
lean_object* v___x_37_; 
if (v_isShared_31_ == 0)
{
lean_ctor_set(v___x_30_, 1, v_a_25_);
v___x_37_ = v___x_30_;
goto v_reusejp_36_;
}
else
{
lean_object* v_reuseFailAlloc_39_; 
v_reuseFailAlloc_39_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_39_, 0, v_head_27_);
lean_ctor_set(v_reuseFailAlloc_39_, 1, v_a_25_);
v___x_37_ = v_reuseFailAlloc_39_;
goto v_reusejp_36_;
}
v_reusejp_36_:
{
v_a_24_ = v_tail_28_;
v_a_25_ = v___x_37_;
goto _start;
}
}
}
}
}
}
static lean_object* _init_lp_AntiRamsey8_AntiRamsey8_s4CanonList___closed__0(void){
_start:
{
lean_object* v___x_41_; lean_object* v___x_42_; 
v___x_41_ = lean_unsigned_to_nat(128u);
v___x_42_ = l_List_range(v___x_41_);
return v___x_42_;
}
}
static lean_object* _init_lp_AntiRamsey8_AntiRamsey8_s4CanonList___closed__1(void){
_start:
{
lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; 
v___x_43_ = lean_box(0);
v___x_44_ = lean_obj_once(&lp_AntiRamsey8_AntiRamsey8_s4CanonList___closed__0, &lp_AntiRamsey8_AntiRamsey8_s4CanonList___closed__0_once, _init_lp_AntiRamsey8_AntiRamsey8_s4CanonList___closed__0);
v___x_45_ = lp_AntiRamsey8_List_filterTR_loop___at___00AntiRamsey8_s4CanonList_spec__0(v___x_44_, v___x_43_);
return v___x_45_;
}
}
static lean_object* _init_lp_AntiRamsey8_AntiRamsey8_s4CanonList(void){
_start:
{
lean_object* v___x_46_; 
v___x_46_ = lean_obj_once(&lp_AntiRamsey8_AntiRamsey8_s4CanonList___closed__1, &lp_AntiRamsey8_AntiRamsey8_s4CanonList___closed__1_once, _init_lp_AntiRamsey8_AntiRamsey8_s4CanonList___closed__1);
return v___x_46_;
}
}
LEAN_EXPORT uint8_t lp_AntiRamsey8_AntiRamsey8_forbids34(lean_object* v_a_47_, lean_object* v_b_48_){
_start:
{
lean_object* v___x_49_; lean_object* v___x_50_; uint8_t v___x_51_; 
v___x_49_ = lean_nat_land(v_a_47_, v_b_48_);
v___x_50_ = lean_unsigned_to_nat(0u);
v___x_51_ = lean_nat_dec_eq(v___x_49_, v___x_50_);
lean_dec(v___x_49_);
if (v___x_51_ == 0)
{
lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; uint8_t v___x_55_; 
v___x_52_ = lean_unsigned_to_nat(255u);
v___x_53_ = lean_nat_sub(v___x_52_, v_b_48_);
v___x_54_ = lean_nat_land(v_a_47_, v___x_53_);
lean_dec(v___x_53_);
v___x_55_ = lean_nat_dec_eq(v___x_54_, v___x_50_);
lean_dec(v___x_54_);
return v___x_55_;
}
else
{
return v___x_51_;
}
}
}
LEAN_EXPORT lean_object* lp_AntiRamsey8_AntiRamsey8_forbids34___boxed(lean_object* v_a_56_, lean_object* v_b_57_){
_start:
{
uint8_t v_res_58_; lean_object* v_r_59_; 
v_res_58_ = lp_AntiRamsey8_AntiRamsey8_forbids34(v_a_56_, v_b_57_);
lean_dec(v_b_57_);
lean_dec(v_a_56_);
v_r_59_ = lean_box(v_res_58_);
return v_r_59_;
}
}
LEAN_EXPORT lean_object* lp_AntiRamsey8___private_AntiRamsey8_Obstructions_0__List_filter_match__1_splitter___redArg(uint8_t v_x_60_, lean_object* v_h__1_61_, lean_object* v_h__2_62_){
_start:
{
if (v_x_60_ == 0)
{
lean_object* v___x_63_; lean_object* v___x_64_; 
lean_dec(v_h__1_61_);
v___x_63_ = lean_box(0);
v___x_64_ = lean_apply_1(v_h__2_62_, v___x_63_);
return v___x_64_;
}
else
{
lean_object* v___x_65_; lean_object* v___x_66_; 
lean_dec(v_h__2_62_);
v___x_65_ = lean_box(0);
v___x_66_ = lean_apply_1(v_h__1_61_, v___x_65_);
return v___x_66_;
}
}
}
LEAN_EXPORT lean_object* lp_AntiRamsey8___private_AntiRamsey8_Obstructions_0__List_filter_match__1_splitter___redArg___boxed(lean_object* v_x_67_, lean_object* v_h__1_68_, lean_object* v_h__2_69_){
_start:
{
uint8_t v_x_24__boxed_70_; lean_object* v_res_71_; 
v_x_24__boxed_70_ = lean_unbox(v_x_67_);
v_res_71_ = lp_AntiRamsey8___private_AntiRamsey8_Obstructions_0__List_filter_match__1_splitter___redArg(v_x_24__boxed_70_, v_h__1_68_, v_h__2_69_);
return v_res_71_;
}
}
LEAN_EXPORT lean_object* lp_AntiRamsey8___private_AntiRamsey8_Obstructions_0__List_filter_match__1_splitter(lean_object* v_motive_72_, uint8_t v_x_73_, lean_object* v_h__1_74_, lean_object* v_h__2_75_){
_start:
{
if (v_x_73_ == 0)
{
lean_object* v___x_76_; lean_object* v___x_77_; 
lean_dec(v_h__1_74_);
v___x_76_ = lean_box(0);
v___x_77_ = lean_apply_1(v_h__2_75_, v___x_76_);
return v___x_77_;
}
else
{
lean_object* v___x_78_; lean_object* v___x_79_; 
lean_dec(v_h__2_75_);
v___x_78_ = lean_box(0);
v___x_79_ = lean_apply_1(v_h__1_74_, v___x_78_);
return v___x_79_;
}
}
}
LEAN_EXPORT lean_object* lp_AntiRamsey8___private_AntiRamsey8_Obstructions_0__List_filter_match__1_splitter___boxed(lean_object* v_motive_80_, lean_object* v_x_81_, lean_object* v_h__1_82_, lean_object* v_h__2_83_){
_start:
{
uint8_t v_x_35__boxed_84_; lean_object* v_res_85_; 
v_x_35__boxed_84_ = lean_unbox(v_x_81_);
v_res_85_ = lp_AntiRamsey8___private_AntiRamsey8_Obstructions_0__List_filter_match__1_splitter(v_motive_80_, v_x_35__boxed_84_, v_h__1_82_, v_h__2_83_);
return v_res_85_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_AntiRamsey8_AntiRamsey8_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_AntiRamsey8_AntiRamsey8_Obstructions(uint8_t builtin) {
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
res = initialize_AntiRamsey8_AntiRamsey8_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
lp_AntiRamsey8_AntiRamsey8_s3List = _init_lp_AntiRamsey8_AntiRamsey8_s3List();
lean_mark_persistent(lp_AntiRamsey8_AntiRamsey8_s3List);
lp_AntiRamsey8_AntiRamsey8_s4CanonList = _init_lp_AntiRamsey8_AntiRamsey8_s4CanonList();
lean_mark_persistent(lp_AntiRamsey8_AntiRamsey8_s4CanonList);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
