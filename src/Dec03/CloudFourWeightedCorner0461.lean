import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0461
def c27288 : Cut := ⟨27288,[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,2152720621883097)]⟩
def f27288 : AnnotatedLeaf := [⟨⟨47084907266852504,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24972686771075431,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t27288 : CornerProof.Search := (.branch (1,1) (.branch (1,3) (.branch (1,0) .done .done) .done) .done)
def c27446 : Cut := ⟨27446,[(16506554754733027,18864634005409174),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(0,5439393586742556),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]⟩
def f27446 : AnnotatedLeaf := [⟨⟨42164015699282498,[0, 2, 1, 11, 8, 4, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨29893578338645437,[0, 9, 6, 7, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t27446 : CornerProof.Search := (.branch (2,3) (.branch (2,0) (.branch (1,3) .done .done) .done) .done)
def c27501 : Cut := ⟨27501,[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,3537118876014220),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f27501 : AnnotatedLeaf := [⟨⟨741880272459751,[5, 1, 3, 4, 12, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨71315713765468184,[0, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t27501 : CornerProof.Search := (.branch (0,1) (.branch (2,3) .done (.branch (1,1) .done .done)) .done)
def c27507 : Cut := ⟨27507,[(56593902016227524,75458536021636699),(28296951008113761,31834069884127981),(0,7074237752028440),(-21757574346970227,-10878787173485114),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(0,2152720621883097)]⟩
def f27507 : AnnotatedLeaf := [⟨⟨51799007086361336,[0, 5, 6, 1, 11, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20258586951566599,[8, 5, 6, 10, 1, 11, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t27507 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (1,3) .done .done)) .done)
def c27511 : Cut := ⟨27511,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def f27511 : AnnotatedLeaf := [⟨⟨53342395578577599,[0, 5, 1, 3, 4]⟩,.terminal⟩,⟨⟨18715198459350336,[0, 2, 1, 3, 7]⟩,.terminal⟩]
def t27511 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (0,0) .done .done)) .done)
def c27512 : Cut := ⟨27512,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f27512 : AnnotatedLeaf := [⟨⟨49383887150522055,[0, 5, 1, 3, 4]⟩,.terminal⟩,⟨⟨22673706887405880,[0, 2, 1, 3, 7]⟩,.terminal⟩]
def t27512 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (0,0) .done .done)) .done)
def c27545 : Cut := ⟨27545,[(56593902016227524,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-12826567351013059,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f27545 : AnnotatedLeaf := [⟨⟨36799992482406169,[0, 9, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35257601555521766,[0, 9, 8, 5, 1, 4]⟩,(.rotate 4 .terminal)⟩]
def t27545 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))
def c27655 : Cut := ⟨27655,[(66026219018932111,75458536021636699),(0,28296951008113761),(219301370312881648,226375608064910089),(-21757574346970227,-5439393586742557),(-6458161865649292,-4305441243766195),(-21757574346970227,0),(-8610882487532389,-525848939403063),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f27655 : AnnotatedLeaf := [⟨⟨65104855436054507,[10, 0, 2, 1, 9]⟩,.terminal⟩,⟨⟨6952738601873428,[2, 12, 1, 10, 11, 0]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t27655 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (2,0) .done .done)) .done)
def cuts : List Cut := [c27288,c27446,c27501,c27507,c27511,c27512,c27545,c27655]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27288,t27288,c27288.box),(f27446,t27446,c27446.box),(f27501,t27501,c27501.box),(f27507,t27507,c27507.box),(f27511,t27511,c27511.box),(f27512,t27512,c27512.box),(f27545,t27545,c27545.box),(f27655,t27655,c27655.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27288 : FifthStrict.CornerKernel.rawCheck f27288 t27288 c27288.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27288 : StrictCut c27288 := physical c27288 f27288 t27288 check27288
theorem check27446 : FifthStrict.CornerKernel.rawCheck f27446 t27446 c27446.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27446 : StrictCut c27446 := physical c27446 f27446 t27446 check27446
theorem check27501 : FifthStrict.CornerKernel.rawCheck f27501 t27501 c27501.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27501 : StrictCut c27501 := physical c27501 f27501 t27501 check27501
theorem check27507 : FifthStrict.CornerKernel.rawCheck f27507 t27507 c27507.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27507 : StrictCut c27507 := physical c27507 f27507 t27507 check27507
theorem check27511 : FifthStrict.CornerKernel.rawCheck f27511 t27511 c27511.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27511 : StrictCut c27511 := physical c27511 f27511 t27511 check27511
theorem check27512 : FifthStrict.CornerKernel.rawCheck f27512 t27512 c27512.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27512 : StrictCut c27512 := physical c27512 f27512 t27512 check27512
theorem check27545 : FifthStrict.CornerKernel.rawCheck f27545 t27545 c27545.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27545 : StrictCut c27545 := physical c27545 f27545 t27545 check27545
theorem check27655 : FifthStrict.CornerKernel.rawCheck f27655 t27655 c27655.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27655 : StrictCut c27655 := physical c27655 f27655 t27655 check27655
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27288
  · exact area27446
  · exact area27501
  · exact area27507
  · exact area27511
  · exact area27512
  · exact area27545
  · exact area27655
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0461
