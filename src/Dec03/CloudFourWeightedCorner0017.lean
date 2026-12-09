import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0017
def c19304 : Cut := ⟨19304,[(0,2358079250676146),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-17678029156913310,-16998104958570491),(15069044353181679,16233744392109967),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f19304 : AnnotatedLeaf := [⟨⟨26870495295368450,[5, 2, 1, 11]⟩,.terminal⟩,⟨⟨45187098742559485,[5, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t19304 : CornerProof.Search := (.branch (1,1) .done .done)
def c19314 : Cut := ⟨19314,[(0,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f19314 : AnnotatedLeaf := [⟨⟨35157586407630657,[2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨36900007630297278,[2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t19314 : CornerProof.Search := (.branch (2,0) .done .done)
def c19427 : Cut := ⟨19427,[(56593902016227524,58951981266903670),(311266461089251372,314803579965265592),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f19427 : AnnotatedLeaf := [⟨⟨44090113386476461,[0, 9, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨27967480651451474,[0, 6, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t19427 : CornerProof.Search := (.branch (2,1) .done .done)
def c19440 : Cut := ⟨19440,[(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f19440 : AnnotatedLeaf := [⟨⟨52541245629178643,[0, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19516348408749292,[0, 9, 2, 7, 1, 4]⟩,(.rotate 5 .terminal)⟩]
def t19440 : CornerProof.Search := (.branch (2,1) .done .done)
def c19503 : Cut := ⟨19503,[(56593902016227524,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(10878787173485113,11218749272656522),(-5381801554707744,-4305441243766195),(3739583090885507,4079545190056917),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f19503 : AnnotatedLeaf := [⟨⟨42734118810063955,[0, 6, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29323475227863980,[0, 6, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t19503 : CornerProof.Search := (.branch (0,3) .done .done)
def c19540 : Cut := ⟨19540,[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f19540 : AnnotatedLeaf := [⟨⟨5751485691044740,[4, 5, 2, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨66306108346883195,[2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t19540 : CornerProof.Search := (.branch (1,3) .done .done)
def c19759 : Cut := ⟨19759,[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-14811998342001762,-12916323731298583),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]⟩
def f19759 : AnnotatedLeaf := [⟨⟨34095594308882677,[2, 10, 1, 8, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨37961999729045258,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t19759 : CornerProof.Search := (.branch (2,1) .done .done)
def c19760 : Cut := ⟨19760,[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(7074237752028440,14148475504056880),(-5439393586742557,0),(-15069044353181680,-12916323731298583),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]⟩
def f19760 : AnnotatedLeaf := [⟨⟨43665939946046328,[0, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨28391654091881607,[0, 6, 2, 7, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t19760 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c19304,c19314,c19427,c19440,c19503,c19540,c19759,c19760]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19304,t19304,c19304.box),(f19314,t19314,c19314.box),(f19427,t19427,c19427.box),(f19440,t19440,c19440.box),(f19503,t19503,c19503.box),(f19540,t19540,c19540.box),(f19759,t19759,c19759.box),(f19760,t19760,c19760.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19304 : FifthStrict.CornerKernel.rawCheck f19304 t19304 c19304.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19304 : StrictCut c19304 := physical c19304 f19304 t19304 check19304
theorem check19314 : FifthStrict.CornerKernel.rawCheck f19314 t19314 c19314.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19314 : StrictCut c19314 := physical c19314 f19314 t19314 check19314
theorem check19427 : FifthStrict.CornerKernel.rawCheck f19427 t19427 c19427.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19427 : StrictCut c19427 := physical c19427 f19427 t19427 check19427
theorem check19440 : FifthStrict.CornerKernel.rawCheck f19440 t19440 c19440.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19440 : StrictCut c19440 := physical c19440 f19440 t19440 check19440
theorem check19503 : FifthStrict.CornerKernel.rawCheck f19503 t19503 c19503.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19503 : StrictCut c19503 := physical c19503 f19503 t19503 check19503
theorem check19540 : FifthStrict.CornerKernel.rawCheck f19540 t19540 c19540.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19540 : StrictCut c19540 := physical c19540 f19540 t19540 check19540
theorem check19759 : FifthStrict.CornerKernel.rawCheck f19759 t19759 c19759.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19759 : StrictCut c19759 := physical c19759 f19759 t19759 check19759
theorem check19760 : FifthStrict.CornerKernel.rawCheck f19760 t19760 c19760.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19760 : StrictCut c19760 := physical c19760 f19760 t19760 check19760
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19304
  · exact area19314
  · exact area19427
  · exact area19440
  · exact area19503
  · exact area19540
  · exact area19759
  · exact area19760
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0017
