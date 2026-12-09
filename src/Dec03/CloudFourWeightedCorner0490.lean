import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0490
def c19385 : Cut := ⟨19385,[(0,9432317002704587),(265283915701066510,268821034577080730),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,4843621399236968),(-679924198342820,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]⟩
def f19385 : AnnotatedLeaf := [⟨⟨8852101687848119,[0, 9, 7, 3, 1, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨46232502776639461,[0, 2, 7, 3, 1, 11, 5, 6]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16972989573440354,[0, 9, 7, 3, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t19385 : CornerProof.Search := (.branch (2,3) (.branch (2,1) (.branch (1,1) .done .done) .done) .done)
def c19529 : Cut := ⟨19529,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f19529 : AnnotatedLeaf := [⟨⟨18366476525637318,[0, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2293195676480938,[0, 9, 6, 2, 7, 10, 11, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨51397921835809678,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩]
def t19529 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) (.branch (1,0) .done .done) .done))
def c19547 : Cut := ⟨19547,[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-13992684042240132,-12916323731298583),(-17678029156913310,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f19547 : AnnotatedLeaf := [⟨⟨51166768568125785,[2, 10, 1, 12, 0, 4, 6]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3696960978976077,[2, 7, 1, 11, 12, 0, 9, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17193864490826073,[0, 9, 6, 2, 1, 8, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩]
def t19547 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) .done (.branch (0,3) .done .done)))
def c19735 : Cut := ⟨19735,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f19735 : AnnotatedLeaf := [⟨⟨34003737449730948,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19005606776281844,[6, 2, 10, 1, 8, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19048249811915143,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t19735 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) (.branch (0,0) .done .done) .done))
def c19975 : Cut := ⟨19975,[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(3537118876014220,14148475504056880),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-15638256561884852),(-14456711889414295,-12916323731298583),(-4079545190056918,-1359848396685640),(-4305441243766195,-265625188326073)]⟩
def f19975 : AnnotatedLeaf := [⟨⟨22090954448369989,[4, 0, 5, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17662190447031601,[4, 0, 5, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32304449142526344,[4, 0, 9, 5, 1, 11, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t19975 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (1,3) .done .done)) .done)
def c19984 : Cut := ⟨19984,[(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f19984 : AnnotatedLeaf := [⟨⟨38694970839273131,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8885617854300700,[0, 5, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨24477005344354104,[0, 9, 5, 10, 1, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t19984 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done (.branch (1,3) .done .done)) .done)
def c20293 : Cut := ⟨20293,[(0,4716158501352293),(120262041784483484,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(10878787173485113,19037877553598947),(8610882487532388,17029957747798978),(0,1359848396685639),(6458161865649291,8610882487532388)]⟩
def f20293 : AnnotatedLeaf := [⟨⟨16100540885499273,[0, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26767675233571820,[0, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨29189377918856841,[0, 9, 1, 11, 4, 7, 12]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩]
def t20293 : CornerProof.Search := (.branch (1,3) (.branch (2,1) (.branch (1,1) .done .done) .done) .done)
def c20424 : Cut := ⟨20424,[(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-19037877553598949,-18357953355256130),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(2152720621883097,6458161865649291)]⟩
def f20424 : AnnotatedLeaf := [⟨⟨33881166257293333,[4, 12, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨12050490994381104,[2, 7, 10, 1, 4, 9]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26125936786253497,[5, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t20424 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done .done) .done))
def cuts : List Cut := [c19385,c19529,c19547,c19735,c19975,c19984,c20293,c20424]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19385,t19385,c19385.box),(f19529,t19529,c19529.box),(f19547,t19547,c19547.box),(f19735,t19735,c19735.box),(f19975,t19975,c19975.box),(f19984,t19984,c19984.box),(f20293,t20293,c20293.box),(f20424,t20424,c20424.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19385 : FifthStrict.CornerKernel.rawCheck f19385 t19385 c19385.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19385 : StrictCut c19385 := physical c19385 f19385 t19385 check19385
theorem check19529 : FifthStrict.CornerKernel.rawCheck f19529 t19529 c19529.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19529 : StrictCut c19529 := physical c19529 f19529 t19529 check19529
theorem check19547 : FifthStrict.CornerKernel.rawCheck f19547 t19547 c19547.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19547 : StrictCut c19547 := physical c19547 f19547 t19547 check19547
theorem check19735 : FifthStrict.CornerKernel.rawCheck f19735 t19735 c19735.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19735 : StrictCut c19735 := physical c19735 f19735 t19735 check19735
theorem check19975 : FifthStrict.CornerKernel.rawCheck f19975 t19975 c19975.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19975 : StrictCut c19975 := physical c19975 f19975 t19975 check19975
theorem check19984 : FifthStrict.CornerKernel.rawCheck f19984 t19984 c19984.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19984 : StrictCut c19984 := physical c19984 f19984 t19984 check19984
theorem check20293 : FifthStrict.CornerKernel.rawCheck f20293 t20293 c20293.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20293 : StrictCut c20293 := physical c20293 f20293 t20293 check20293
theorem check20424 : FifthStrict.CornerKernel.rawCheck f20424 t20424 c20424.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20424 : StrictCut c20424 := physical c20424 f20424 t20424 check20424
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19385
  · exact area19529
  · exact area19547
  · exact area19735
  · exact area19975
  · exact area19984
  · exact area20293
  · exact area20424
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0490
