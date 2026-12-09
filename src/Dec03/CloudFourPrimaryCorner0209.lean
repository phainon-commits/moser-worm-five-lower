import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0209
def c33435 : Cut := ⟨33435,[(63668139768255964,66026219018932111),(346637649849393573,350174768725407793),(7074237752028440,7958517471031995),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-10666473796108001,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1614540466412324)]⟩
def f33435 : AnnotatedLeaf := [⟨⟨10126211439355648,[9, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨61931382598572288,[1, 11, 4, 0, 9, 2]⟩,.terminal⟩]
def t33435 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) (.branch (2,3) (.branch (0,3) .done (.branch (1,1) .done (.branch (1,0) .done .done))) .done) .done))
def c33824 : Cut := ⟨33824,[(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,10611356628042660),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4079545190056918,-3399620991714099),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33824 : AnnotatedLeaf := [⟨⟨49638929812081664,[2, 1, 11, 3, 5, 0, 6]⟩,.terminal⟩,⟨⟨22418664225846272,[0, 6, 2, 10, 1, 3, 5]⟩,.terminal⟩]
def t33824 : CornerProof.Search := (.branch (0,3) (.branch (2,0) (.branch (1,1) (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done .done) .done)) .done) .done) .done)
def c34337 : Cut := ⟨34337,[(0,4716158501352293),(120262041784483484,123799160660497704),(6189958033024885,7074237752028440),(10878787173485113,12238635570170752),(11839963420357033,12378143575827807),(5439393586742556,6799241983428195),(10763603109415485,12916323731298582),(-2039772595028460,-1359848396685640),(2152720621883097,4305441243766194)]⟩
def f34337 : AnnotatedLeaf := [⟨⟨39338157321726208,[0, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨32719436716201728,[0, 1, 6, 4, 7, 12]⟩,.terminal⟩]
def t34337 : CornerProof.Search := (.branch (1,1) (.branch (2,3) .done (.branch (0,1) (.branch (2,0) .done (.branch (0,3) .done (.branch (0,0) .done .done))) .done)) .done)
def c34397 : Cut := ⟨34397,[(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(0,1076360310941548)]⟩
def f34397 : AnnotatedLeaf := [⟨⟨69791652744476928,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨2265941293451008,[0, 9, 8, 10, 1, 6, 4]⟩,.terminal⟩]
def t34397 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) (.branch (0,1) (.branch (2,3) .done (.branch (1,0) (.branch (1,1) .done .done) .done)) .done) .done))
def c34792 : Cut := ⟨34792,[(68384298269608258,70742377520284405),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8839014578456653,9518938776799473),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-8610882487532389,-5526040681845343),(-2719696793371279,0),(-3148645922903869,0)]⟩
def f34792 : AnnotatedLeaf := [⟨⟨17486464503598592,[0, 9, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨54571129534329344,[2, 1, 3, 4, 0]⟩,.terminal⟩]
def t34792 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) (.branch (0,1) (.branch (1,1) (.branch (2,0) .done (.branch (1,0) .done .done)) .done) .done) .done))
def c2324 : Cut := ⟨2324,[(68973818082277294,69563337894946331),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-9956332876209325,-9687242798473938),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f2324 : AnnotatedLeaf := [⟨⟨39106760128590336,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨16829947865739520,[1, 4, 12, 0, 9, 6, 2, 7]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨16120886043598080,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t2324 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done (.branch (2,3) .done (.branch (2,0) .done (.branch (0,0) .done .done)))) .done))
def c4162 : Cut := ⟨4162,[(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f4162 : AnnotatedLeaf := [⟨⟨49827585843195136,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨11988837116481280,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨10241171078251520,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩]
def t4162 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (2,1) (.branch (1,3) (.branch (0,1) .done (.branch (0,0) .done .done)) .done) .done) .done))
def c4544 : Cut := ⟨4544,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f4544 : AnnotatedLeaf := [⟨⟨23357952908998656,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨16391162278262016,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨32308478850667264,[6, 2, 10, 1, 11, 8, 5, 0]⟩,.terminal⟩]
def t4544 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (2,1) .done (.branch (1,0) .done (.branch (0,0) (.branch (2,3) .done .done) .done))) .done) .done)
def cuts : List Cut := [c33435,c33824,c34337,c34397,c34792,c2324,c4162,c4544]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33435,t33435,c33435.box),(f33824,t33824,c33824.box),(f34337,t34337,c34337.box),(f34397,t34397,c34397.box),(f34792,t34792,c34792.box),(f2324,t2324,c2324.box),(f4162,t4162,c4162.box),(f4544,t4544,c4544.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33435 : FifthStrict.CornerKernel.rawCheck f33435 t33435 c33435.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33435 : StrictCut c33435 := physical c33435 f33435 t33435 check33435
theorem check33824 : FifthStrict.CornerKernel.rawCheck f33824 t33824 c33824.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33824 : StrictCut c33824 := physical c33824 f33824 t33824 check33824
theorem check34337 : FifthStrict.CornerKernel.rawCheck f34337 t34337 c34337.box = true := check_of_batch batchCheckOK 2 rfl
theorem area34337 : StrictCut c34337 := physical c34337 f34337 t34337 check34337
theorem check34397 : FifthStrict.CornerKernel.rawCheck f34397 t34397 c34397.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34397 : StrictCut c34397 := physical c34397 f34397 t34397 check34397
theorem check34792 : FifthStrict.CornerKernel.rawCheck f34792 t34792 c34792.box = true := check_of_batch batchCheckOK 4 rfl
theorem area34792 : StrictCut c34792 := physical c34792 f34792 t34792 check34792
theorem check2324 : FifthStrict.CornerKernel.rawCheck f2324 t2324 c2324.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2324 : StrictCut c2324 := physical c2324 f2324 t2324 check2324
theorem check4162 : FifthStrict.CornerKernel.rawCheck f4162 t4162 c4162.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4162 : StrictCut c4162 := physical c4162 f4162 t4162 check4162
theorem check4544 : FifthStrict.CornerKernel.rawCheck f4544 t4544 c4544.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4544 : StrictCut c4544 := physical c4544 f4544 t4544 check4544
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33435
  · exact area33824
  · exact area34337
  · exact area34397
  · exact area34792
  · exact area2324
  · exact area4162
  · exact area4544
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0209
