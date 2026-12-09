import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0481
def c10358 : Cut := ⟨10358,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f10358 : AnnotatedLeaf := [⟨⟨23113604952179751,[6, 2, 7, 10, 1, 11, 3, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11899682808740629,[6, 2, 7, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨37044306277007555,[6, 2, 7, 10, 1, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩]
def t10358 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (1,1) .done .done) .done))
def c10375 : Cut := ⟨10375,[(66026219018932111,75458536021636699),(385545957485549994,389083076361564214),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f10375 : AnnotatedLeaf := [⟨⟨26672444709924829,[2, 1, 8, 0, 5]⟩,.terminal⟩,⟨⟨4974456156558852,[0, 5, 6, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨40410693171444254,[0, 5, 6, 7, 1, 8, 4]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t10375 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done (.branch (1,3) .done .done)))
def c10643 : Cut := ⟨10643,[(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,14148475504056880),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-8159090380113836,-5439393586742557),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]⟩
def f10643 : AnnotatedLeaf := [⟨⟨5957616670968586,[0, 2, 5, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10767305212424372,[0, 8, 5, 1, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨55332672154534977,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩]
def t10643 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))
def c10660 : Cut := ⟨10660,[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f10660 : AnnotatedLeaf := [⟨⟨17510856367407647,[4, 7, 0, 2, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨40620620793940365,[9, 8, 5, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨13926116876579923,[9, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t10660 : CornerProof.Search := (.branch (1,3) (.branch (0,1) (.branch (1,0) .done .done) .done) .done)
def c10685 : Cut := ⟨10685,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]⟩
def f10685 : AnnotatedLeaf := [⟨⟨33058221263598508,[0, 8, 5, 12, 1, 9, 6, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24989867463221894,[8, 12, 1, 6, 10, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨14009505311107533,[0, 8, 12, 1, 6, 10]⟩,.terminal⟩]
def t10685 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done (.branch (1,0) .done .done)))
def c10688 : Cut := ⟨10688,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]⟩
def f10688 : AnnotatedLeaf := [⟨⟨33058221263598508,[0, 8, 5, 12, 1, 9, 6, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24989867463221894,[8, 12, 1, 6, 10, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨14009505311107533,[0, 8, 12, 1, 6, 10]⟩,.terminal⟩]
def t10688 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done (.branch (1,0) .done .done)))
def c10690 : Cut := ⟨10690,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]⟩
def f10690 : AnnotatedLeaf := [⟨⟨48813550284905539,[8, 12, 1, 9, 6, 4, 0]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9927285883591882,[0, 8, 12, 1, 10]⟩,.terminal⟩,⟨⟨13316757869430513,[0, 2, 1, 9, 6, 10]⟩,(.rotate 1 .terminal)⟩]
def t10690 : CornerProof.Search := (.branch (2,0) (.branch (1,3) (.branch (1,1) .done .done) .done) .done)
def c10692 : Cut := ⟨10692,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]⟩
def f10692 : AnnotatedLeaf := [⟨⟨34524744118814662,[8, 1, 9, 6, 10, 11]⟩,.terminal⟩,⟨⟨32223421714820532,[0, 8, 12, 1, 6, 10]⟩,.terminal⟩,⟨⟨5309428204292740,[2, 1, 6, 10, 11]⟩,.terminal⟩]
def t10692 : CornerProof.Search := (.branch (1,3) (.branch (2,0) .done (.branch (2,1) .done .done)) .done)
def cuts : List Cut := [c10358,c10375,c10643,c10660,c10685,c10688,c10690,c10692]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10358,t10358,c10358.box),(f10375,t10375,c10375.box),(f10643,t10643,c10643.box),(f10660,t10660,c10660.box),(f10685,t10685,c10685.box),(f10688,t10688,c10688.box),(f10690,t10690,c10690.box),(f10692,t10692,c10692.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10358 : FifthStrict.CornerKernel.rawCheck f10358 t10358 c10358.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10358 : StrictCut c10358 := physical c10358 f10358 t10358 check10358
theorem check10375 : FifthStrict.CornerKernel.rawCheck f10375 t10375 c10375.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10375 : StrictCut c10375 := physical c10375 f10375 t10375 check10375
theorem check10643 : FifthStrict.CornerKernel.rawCheck f10643 t10643 c10643.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10643 : StrictCut c10643 := physical c10643 f10643 t10643 check10643
theorem check10660 : FifthStrict.CornerKernel.rawCheck f10660 t10660 c10660.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10660 : StrictCut c10660 := physical c10660 f10660 t10660 check10660
theorem check10685 : FifthStrict.CornerKernel.rawCheck f10685 t10685 c10685.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10685 : StrictCut c10685 := physical c10685 f10685 t10685 check10685
theorem check10688 : FifthStrict.CornerKernel.rawCheck f10688 t10688 c10688.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10688 : StrictCut c10688 := physical c10688 f10688 t10688 check10688
theorem check10690 : FifthStrict.CornerKernel.rawCheck f10690 t10690 c10690.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10690 : StrictCut c10690 := physical c10690 f10690 t10690 check10690
theorem check10692 : FifthStrict.CornerKernel.rawCheck f10692 t10692 c10692.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10692 : StrictCut c10692 := physical c10692 f10692 t10692 check10692
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10358
  · exact area10375
  · exact area10643
  · exact area10660
  · exact area10685
  · exact area10688
  · exact area10690
  · exact area10692
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0481
