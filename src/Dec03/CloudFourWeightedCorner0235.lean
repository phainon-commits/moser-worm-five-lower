import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0235
def c11679 : Cut := ⟨11679,[(68384298269608258,69563337894946331),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,0)]⟩
def f11679 : AnnotatedLeaf := [⟨⟨31866896520133959,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨40190697517793976,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t11679 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done .done) .done)
def c12030 : Cut := ⟨12030,[(61310060517579817,63668139768255964),(316572139403272702,318340698841279812),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11839963420357035,-10763603109415486),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
def f12030 : AnnotatedLeaf := [⟨⟨58205551070982310,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13852042966945625,[0, 9, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t12030 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done .done) .done)
def c12125 : Cut := ⟨12125,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f12125 : AnnotatedLeaf := [⟨⟨48743955475316640,[0, 2, 7, 1, 5, 12]⟩,.terminal⟩,⟨⟨23313638562611295,[0, 6, 2, 3, 4, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t12125 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done .done) .done)
def c12126 : Cut := ⟨12126,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f12126 : AnnotatedLeaf := [⟨⟨4732366419597446,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨67325227618330489,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t12126 : CornerProof.Search := (.branch (2,1) .done (.branch (0,0) .done .done))
def c12149 : Cut := ⟨12149,[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f12149 : AnnotatedLeaf := [⟨⟨41282972541012336,[0, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30774621496915599,[9, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t12149 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done .done) .done)
def c12187 : Cut := ⟨12187,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f12187 : AnnotatedLeaf := [⟨⟨4554113946346122,[6, 2, 10, 1, 11, 8, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨67503480091581813,[4, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t12187 : CornerProof.Search := (.branch (1,3) (.branch (0,0) .done .done) .done)
def c12348 : Cut := ⟨12348,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f12348 : AnnotatedLeaf := [⟨⟨9956893340175751,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨62100700697752184,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t12348 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done .done))
def c12530 : Cut := ⟨12530,[(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,9149062643003162),(-16318180760227671,-13598483966856393),(10225422953944710,10494513031680097),(-5439393586742557,-2719696793371279),(1076360310941548,4305441243766194)]⟩
def f12530 : AnnotatedLeaf := [⟨⟨3510602386683456,[4, 7, 9, 10, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨68546991651244479,[4, 7, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t12530 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def cuts : List Cut := [c11679,c12030,c12125,c12126,c12149,c12187,c12348,c12530]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11679,t11679,c11679.box),(f12030,t12030,c12030.box),(f12125,t12125,c12125.box),(f12126,t12126,c12126.box),(f12149,t12149,c12149.box),(f12187,t12187,c12187.box),(f12348,t12348,c12348.box),(f12530,t12530,c12530.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11679 : FifthStrict.CornerKernel.rawCheck f11679 t11679 c11679.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11679 : StrictCut c11679 := physical c11679 f11679 t11679 check11679
theorem check12030 : FifthStrict.CornerKernel.rawCheck f12030 t12030 c12030.box = true := check_of_batch batchCheckOK 1 rfl
theorem area12030 : StrictCut c12030 := physical c12030 f12030 t12030 check12030
theorem check12125 : FifthStrict.CornerKernel.rawCheck f12125 t12125 c12125.box = true := check_of_batch batchCheckOK 2 rfl
theorem area12125 : StrictCut c12125 := physical c12125 f12125 t12125 check12125
theorem check12126 : FifthStrict.CornerKernel.rawCheck f12126 t12126 c12126.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12126 : StrictCut c12126 := physical c12126 f12126 t12126 check12126
theorem check12149 : FifthStrict.CornerKernel.rawCheck f12149 t12149 c12149.box = true := check_of_batch batchCheckOK 4 rfl
theorem area12149 : StrictCut c12149 := physical c12149 f12149 t12149 check12149
theorem check12187 : FifthStrict.CornerKernel.rawCheck f12187 t12187 c12187.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12187 : StrictCut c12187 := physical c12187 f12187 t12187 check12187
theorem check12348 : FifthStrict.CornerKernel.rawCheck f12348 t12348 c12348.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12348 : StrictCut c12348 := physical c12348 f12348 t12348 check12348
theorem check12530 : FifthStrict.CornerKernel.rawCheck f12530 t12530 c12530.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12530 : StrictCut c12530 := physical c12530 f12530 t12530 check12530
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11679
  · exact area12030
  · exact area12125
  · exact area12126
  · exact area12149
  · exact area12187
  · exact area12348
  · exact area12530
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0235
