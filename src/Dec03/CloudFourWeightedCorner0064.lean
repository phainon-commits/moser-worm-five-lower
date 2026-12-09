import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0064
def c27282 : Cut := ⟨27282,[(11790396253380733,14148475504056880),(438602740625763297,452751216129820178),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-21757574346970227,-13598483966856393),(10763603109415485,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f27282 : AnnotatedLeaf := [⟨⟨31346535878727330,[4, 2, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10365440453185852,[4, 2, 6, 1, 11]⟩,.terminal⟩,⟨⟨30345617706014753,[8, 2, 10, 1, 11, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t27282 : CornerProof.Search := (.branch (0,0) .done .done)
def c27381 : Cut := ⟨27381,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,14148475504056880),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]⟩
def f27381 : AnnotatedLeaf := [⟨⟨43243981267826546,[0, 6, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨16033724472621288,[6, 2, 7, 1, 3, 5, 0]⟩,.terminal⟩,⟨⟨12779888297480100,[2, 7, 1, 4, 0, 6]⟩,(.rotate 3 .terminal)⟩]
def t27381 : CornerProof.Search := (.branch (1,3) .done .done)
def c27417 : Cut := ⟨27417,[(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(0,7074237752028440),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]⟩
def f27417 : AnnotatedLeaf := [⟨⟨38350053003427186,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7751972611904510,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨25955568422596239,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t27417 : CornerProof.Search := (.branch (1,0) .done .done)
def c27452 : Cut := ⟨27452,[(58362461454234633,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-7534522176590841,-6458161865649292),(-19037877553598949,-16318180760227671),(-10647991743813213,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f27452 : AnnotatedLeaf := [⟨⟨13178271316197742,[4, 0, 5, 6, 1, 11, 7]⟩,(.rotate 2 .terminal)⟩,⟨⟨18557606771807130,[4, 9, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40321715949923062,[4, 0, 5, 6, 10, 1, 7]⟩,(.rotate 1 .terminal)⟩]
def t27452 : CornerProof.Search := (.branch (1,3) .done .done)
def c27458 : Cut := ⟨27458,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-5381801554707744,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-1130615355796466),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]⟩
def f27458 : AnnotatedLeaf := [⟨⟨19783478087581283,[2, 7, 1, 10, 11, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31701816895648708,[10, 0, 6, 2, 1, 9, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20572299054697943,[2, 7, 1, 9, 8, 10, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t27458 : CornerProof.Search := (.branch (1,3) .done .done)
def c27462 : Cut := ⟨27462,[(66026219018932111,75458536021636699),(367860363105478894,382008838609535774),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6369142634550776,-4305441243766195),(-21757574346970227,-10878787173485114),(-12246941829179490,-8610882487532389),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f27462 : AnnotatedLeaf := [⟨⟨103791902567419,[6, 7, 1, 10, 11, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21357254636297627,[10, 5, 2, 1, 8]⟩,.terminal⟩,⟨⟨50596547499062888,[10, 0, 6, 7, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t27462 : CornerProof.Search := (.branch (1,0) .done .done)
def c27477 : Cut := ⟨27477,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-7037144633744)]⟩
def f27477 : AnnotatedLeaf := [⟨⟨5932912661601405,[0, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7531097711491781,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨58593583664834749,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27477 : CornerProof.Search := (.branch (2,1) .done .done)
def c27536 : Cut := ⟨27536,[(70742377520284405,75458536021636699),(30065510446120871,31834069884127981),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-6952732765208311),(-19377839652770359,-19037877553598949),(-13454503886769358,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f27536 : AnnotatedLeaf := [⟨⟨34124736849869812,[4, 9, 5, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2464787001624209,[4, 9, 5, 2, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35468070186433914,[4, 9, 5, 2, 6, 10, 1, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t27536 : CornerProof.Search := (.branch (0,1) .done .done)
def cuts : List Cut := [c27282,c27381,c27417,c27452,c27458,c27462,c27477,c27536]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27282,t27282,c27282.box),(f27381,t27381,c27381.box),(f27417,t27417,c27417.box),(f27452,t27452,c27452.box),(f27458,t27458,c27458.box),(f27462,t27462,c27462.box),(f27477,t27477,c27477.box),(f27536,t27536,c27536.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27282 : FifthStrict.CornerKernel.rawCheck f27282 t27282 c27282.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27282 : StrictCut c27282 := physical c27282 f27282 t27282 check27282
theorem check27381 : FifthStrict.CornerKernel.rawCheck f27381 t27381 c27381.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27381 : StrictCut c27381 := physical c27381 f27381 t27381 check27381
theorem check27417 : FifthStrict.CornerKernel.rawCheck f27417 t27417 c27417.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27417 : StrictCut c27417 := physical c27417 f27417 t27417 check27417
theorem check27452 : FifthStrict.CornerKernel.rawCheck f27452 t27452 c27452.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27452 : StrictCut c27452 := physical c27452 f27452 t27452 check27452
theorem check27458 : FifthStrict.CornerKernel.rawCheck f27458 t27458 c27458.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27458 : StrictCut c27458 := physical c27458 f27458 t27458 check27458
theorem check27462 : FifthStrict.CornerKernel.rawCheck f27462 t27462 c27462.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27462 : StrictCut c27462 := physical c27462 f27462 t27462 check27462
theorem check27477 : FifthStrict.CornerKernel.rawCheck f27477 t27477 c27477.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27477 : StrictCut c27477 := physical c27477 f27477 t27477 check27477
theorem check27536 : FifthStrict.CornerKernel.rawCheck f27536 t27536 c27536.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27536 : StrictCut c27536 := physical c27536 f27536 t27536 check27536
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27282
  · exact area27381
  · exact area27417
  · exact area27452
  · exact area27458
  · exact area27462
  · exact area27477
  · exact area27536
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0064
