import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0892
def c18341 : Cut := ⟨18341,[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-1359848396685640,0),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f18341 : AnnotatedLeaf := [⟨⟨2870899713382792,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33175629490541340,[2, 7, 10, 1, 11, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2454921238591427,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17317680927863937,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨9737851018232445,[2, 7, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6500611649315992,[2, 10, 1, 11, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t18341 : CornerProof.Search := (.branch (0,3) (.branch (0,1) (.branch (2,3) .done (.branch (0,0) (.branch (1,0) .done .done) .done)) .done) .done)
def c18343 : Cut := ⟨18343,[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-1359848396685640,0),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f18343 : AnnotatedLeaf := [⟨⟨2870899713382792,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33175629490541340,[2, 7, 10, 1, 11, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2454921238591427,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17317680927863937,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨9737851018232445,[2, 7, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6500611649315992,[2, 10, 1, 11, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t18343 : CornerProof.Search := (.branch (0,3) (.branch (0,1) (.branch (1,3) (.branch (2,3) .done .done) (.branch (0,0) .done .done)) .done) .done)
def c18390 : Cut := ⟨18390,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def f18390 : AnnotatedLeaf := [⟨⟨7387847783617285,[4, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨9706251149729326,[9, 2, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨14032480140358105,[9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20894211579366968,[4, 0, 6, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3806203386207916,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨16230599998648333,[9, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t18390 : CornerProof.Search := (.branch (2,1) .done (.branch (0,0) .done (.branch (0,3) .done (.branch (2,0) (.branch (1,1) .done .done) .done))))
def c18650 : Cut := ⟨18650,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12918559768513574,-12578597669342164),(-10225422953944712,-9687242798473938),(-4079545190056918,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f18650 : AnnotatedLeaf := [⟨⟨8435186393109561,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨23089861951854391,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14162012600653409,[0, 9, 6, 2, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16902844964479090,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7652355430452916,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨1815332697378566,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩]
def t18650 : CornerProof.Search := (.branch (0,3) .done (.branch (1,1) .done (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done .done) .done))))
def c19009 : Cut := ⟨19009,[(62489100142917890,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(4759469388399736,5439393586742556),(-9687242798473938,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f19009 : AnnotatedLeaf := [⟨⟨180369669298976,[0, 9, 8, 5, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15567144113726375,[0, 9, 8, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21668909761680655,[0, 9, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7804357033813845,[0, 9, 8, 5, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20540611563063965,[0, 9, 8, 5, 10, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6296201896344116,[0, 9, 5, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t19009 : CornerProof.Search := (.branch (0,3) (.branch (0,0) (.branch (1,0) .done (.branch (1,1) (.branch (1,3) .done .done) .done)) .done) .done)
def c19204 : Cut := ⟨19204,[(63668139768255964,66026219018932111),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f19204 : AnnotatedLeaf := [⟨⟨10753613610285205,[0, 9, 8, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8200820726060229,[0, 9, 8, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨11527012594179687,[0, 2, 10, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22108582934263860,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨4146649432847637,[0, 9, 7, 8, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨15320914740291314,[0, 9, 8, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t19204 : CornerProof.Search := (.branch (1,3) .done (.branch (2,0) .done (.branch (0,3) (.branch (0,0) (.branch (1,0) .done .done) .done) .done)))
def c19262 : Cut := ⟨19262,[(58951981266903670,61310060517579817),(328952055469322472,339563412097365133),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-8159090380113836,-2719696793371279),(-6458161865649292,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f19262 : AnnotatedLeaf := [⟨⟨11153951839359133,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15388802937755131,[0, 9, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨7542616470644097,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18472822923498153,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15397297375162204,[0, 9, 2, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨4102102491509215,[0, 9, 6, 2, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t19262 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (2,1) .done (.branch (1,3) (.branch (0,0) .done .done) .done))) .done)
def c19272 : Cut := ⟨19272,[(61310060517579817,63668139768255964),(328952055469322472,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-6458161865649292,-2152720621883098),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f19272 : AnnotatedLeaf := [⟨⟨20390171128256648,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13439007194034567,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨18291659216096991,[0, 9, 6, 2, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2691329955075291,[0, 9, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨5485358843234333,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨11760067701230104,[9, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩]
def t19272 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) .done (.branch (1,0) .done (.branch (0,1) (.branch (1,3) .done .done) .done))))
def cuts : List Cut := [c18341,c18343,c18390,c18650,c19009,c19204,c19262,c19272]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18341,t18341,c18341.box),(f18343,t18343,c18343.box),(f18390,t18390,c18390.box),(f18650,t18650,c18650.box),(f19009,t19009,c19009.box),(f19204,t19204,c19204.box),(f19262,t19262,c19262.box),(f19272,t19272,c19272.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18341 : FifthStrict.CornerKernel.rawCheck f18341 t18341 c18341.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18341 : StrictCut c18341 := physical c18341 f18341 t18341 check18341
theorem check18343 : FifthStrict.CornerKernel.rawCheck f18343 t18343 c18343.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18343 : StrictCut c18343 := physical c18343 f18343 t18343 check18343
theorem check18390 : FifthStrict.CornerKernel.rawCheck f18390 t18390 c18390.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18390 : StrictCut c18390 := physical c18390 f18390 t18390 check18390
theorem check18650 : FifthStrict.CornerKernel.rawCheck f18650 t18650 c18650.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18650 : StrictCut c18650 := physical c18650 f18650 t18650 check18650
theorem check19009 : FifthStrict.CornerKernel.rawCheck f19009 t19009 c19009.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19009 : StrictCut c19009 := physical c19009 f19009 t19009 check19009
theorem check19204 : FifthStrict.CornerKernel.rawCheck f19204 t19204 c19204.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19204 : StrictCut c19204 := physical c19204 f19204 t19204 check19204
theorem check19262 : FifthStrict.CornerKernel.rawCheck f19262 t19262 c19262.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19262 : StrictCut c19262 := physical c19262 f19262 t19262 check19262
theorem check19272 : FifthStrict.CornerKernel.rawCheck f19272 t19272 c19272.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19272 : StrictCut c19272 := physical c19272 f19272 t19272 check19272
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18341
  · exact area18343
  · exact area18390
  · exact area18650
  · exact area19009
  · exact area19204
  · exact area19262
  · exact area19272
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0892
