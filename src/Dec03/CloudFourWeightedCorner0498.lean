import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0498
def c28277 : Cut := ⟨28277,[(66026219018932111,68384298269608258),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f28277 : AnnotatedLeaf := [⟨⟨6192295500555972,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10366958047808444,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨55498340489563518,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t28277 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))
def c28366 : Cut := ⟨28366,[(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-6458161865649292,-5381801554707744),(-19037877553598949,-10878787173485114),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f28366 : AnnotatedLeaf := [⟨⟨37605310891562625,[4, 0, 9, 6, 2, 7, 1, 11, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨15218511330824326,[2, 7, 10, 1, 11, 4, 0, 9, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩,⟨⟨19233771815540984,[2, 10, 1, 5, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t28366 : CornerProof.Search := (.branch (1,3) .done (.branch (2,3) (.branch (1,0) .done .done) .done))
def c28374 : Cut := ⟨28374,[(66026219018932111,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-22437498545313047,-21757574346970227),(-8610882487532389,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f28374 : AnnotatedLeaf := [⟨⟨12403521179584055,[4, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35790813411941219,[4, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23863259446402660,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t28374 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done (.branch (0,3) .done .done)) .done)
def c28394 : Cut := ⟨28394,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f28394 : AnnotatedLeaf := [⟨⟨27502345999632888,[4, 0, 9, 6, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨29178882081766871,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15376365956528176,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t28394 : CornerProof.Search := (.branch (1,0) .done (.branch (2,3) (.branch (2,1) .done .done) .done))
def c28503 : Cut := ⟨28503,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,10611356628042660),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-10225422953944712),(-4079545190056918,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f28503 : AnnotatedLeaf := [⟨⟨2388164414888790,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨59658384352425545,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10011045270613600,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t28503 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,0) .done .done)) .done)
def c28553 : Cut := ⟨28553,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,10611356628042660),(-19717801751941769,-19037877553598949),(-8610882487532389,-7534522176590841),(-12238635570170754,-11558711371827934),(-9687242798473938,-9149062643003164),(-4079545190056918,0),(-2152720621883098,0)]⟩
def f28553 : AnnotatedLeaf := [⟨⟨16895611030563262,[4, 0, 2, 7, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20736898034294063,[4, 0, 9, 2, 7, 1, 11, 8]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨34425084973070609,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28553 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (0,1) .done .done)) .done)
def c28673 : Cut := ⟨28673,[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(0,2152720621883097)]⟩
def f28673 : AnnotatedLeaf := [⟨⟨30346612214582046,[2, 7, 1, 11, 8, 5, 4, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨32602532569724759,[2, 7, 1, 12, 9]⟩,.terminal⟩,⟨⟨9108449253621129,[2, 1, 8, 5, 4, 9, 6]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t28673 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done (.branch (2,1) .done .done)) .done)
def c28771 : Cut := ⟨28771,[(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]⟩
def f28771 : AnnotatedLeaf := [⟨⟨15670455279263973,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20669544977862126,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35717593780801836,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t28771 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (2,0) .done .done)) .done)
def cuts : List Cut := [c28277,c28366,c28374,c28394,c28503,c28553,c28673,c28771]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28277,t28277,c28277.box),(f28366,t28366,c28366.box),(f28374,t28374,c28374.box),(f28394,t28394,c28394.box),(f28503,t28503,c28503.box),(f28553,t28553,c28553.box),(f28673,t28673,c28673.box),(f28771,t28771,c28771.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28277 : FifthStrict.CornerKernel.rawCheck f28277 t28277 c28277.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28277 : StrictCut c28277 := physical c28277 f28277 t28277 check28277
theorem check28366 : FifthStrict.CornerKernel.rawCheck f28366 t28366 c28366.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28366 : StrictCut c28366 := physical c28366 f28366 t28366 check28366
theorem check28374 : FifthStrict.CornerKernel.rawCheck f28374 t28374 c28374.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28374 : StrictCut c28374 := physical c28374 f28374 t28374 check28374
theorem check28394 : FifthStrict.CornerKernel.rawCheck f28394 t28394 c28394.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28394 : StrictCut c28394 := physical c28394 f28394 t28394 check28394
theorem check28503 : FifthStrict.CornerKernel.rawCheck f28503 t28503 c28503.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28503 : StrictCut c28503 := physical c28503 f28503 t28503 check28503
theorem check28553 : FifthStrict.CornerKernel.rawCheck f28553 t28553 c28553.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28553 : StrictCut c28553 := physical c28553 f28553 t28553 check28553
theorem check28673 : FifthStrict.CornerKernel.rawCheck f28673 t28673 c28673.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28673 : StrictCut c28673 := physical c28673 f28673 t28673 check28673
theorem check28771 : FifthStrict.CornerKernel.rawCheck f28771 t28771 c28771.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28771 : StrictCut c28771 := physical c28771 f28771 t28771 check28771
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28277
  · exact area28366
  · exact area28374
  · exact area28394
  · exact area28503
  · exact area28553
  · exact area28673
  · exact area28771
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0498
