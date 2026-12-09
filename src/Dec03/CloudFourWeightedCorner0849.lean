import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0849
def c28478 : Cut := ⟨28478,[(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,14148475504056880),(-17678029156913310,-16998104958570491),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f28478 : AnnotatedLeaf := [⟨⟨53643986964287025,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨604004334674852,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7514813984761088,[0, 9, 6, 2, 7, 1, 12, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10294788754204969,[0, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t28478 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) (.branch (1,0) .done (.branch (2,0) .done .done)) .done)) .done)
def c28708 : Cut := ⟨28708,[(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-679924198342820,0),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-12916323731298583,-10763603109415486),(1359848396685639,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f28708 : AnnotatedLeaf := [⟨⟨4885194379598804,[0, 9, 2, 7, 10, 1, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32099410811654040,[0, 9, 2, 7, 10, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨24204316397665081,[0, 9, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10868672449010009,[0, 2, 7, 10, 1, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t28708 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (1,3) (.branch (1,0) (.branch (0,0) .done .done) .done) .done)))
def c28755 : Cut := ⟨28755,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(0,1359848396685639),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f28755 : AnnotatedLeaf := [⟨⟨6224223644013426,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22321627790386635,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8724655735968347,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨34787086867559526,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t28755 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (0,3) .done (.branch (0,0) (.branch (2,0) .done .done) .done))) .done)
def c28885 : Cut := ⟨28885,[(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f28885 : AnnotatedLeaf := [⟨⟨10566483508086834,[2, 10, 1, 7, 0, 9, 5]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨35262277661029264,[2, 6, 10, 1, 7, 0, 9, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14773365671764643,[4, 5, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11455467197047194,[0, 9, 2, 6, 10, 1, 11, 7, 12]⟩,(.cut 2 7 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t28885 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (0,1) .done (.branch (1,3) .done (.branch (0,3) .done .done)))))
def c28973 : Cut := ⟨28973,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,10878787173485113),(-4305441243766195,0)]⟩
def f28973 : AnnotatedLeaf := [⟨⟨25306707154164861,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12149061747799723,[0, 5, 11, 7, 12]⟩,.terminal⟩,⟨⟨14032298136908046,[0, 9, 5, 11, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨20569526999055304,[5, 10, 1, 7, 0]⟩,.terminal⟩]
def t28973 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done (.branch (1,1) .done .done)) (.branch (1,3) .done (.branch (1,1) .done .done)))
def c29001 : Cut := ⟨29001,[(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f29001 : AnnotatedLeaf := [⟨⟨15281989891831286,[5, 10, 1, 3, 7, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30727382699992155,[2, 10, 11, 7, 12, 0]⟩,.terminal⟩,⟨⟨11318064966489505,[0, 9, 5, 10, 11, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨14730156479614988,[0, 9, 5, 10, 1, 3, 4]⟩,(.rotate 5 .terminal)⟩]
def t29001 : CornerProof.Search := (.branch (2,0) (.branch (0,1) (.branch (1,3) .done (.branch (2,3) .done (.branch (2,1) .done .done))) .done) .done)
def c29043 : Cut := ⟨29043,[(56593902016227524,58951981266903670),(7074237752028440,28296951008113761),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-5912953933031998,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f29043 : AnnotatedLeaf := [⟨⟨11654926436396662,[4, 0, 2, 1, 9, 7, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1787546714472121,[11, 2, 1, 10]⟩,.terminal⟩,⟨⟨6292930704043778,[4, 11, 0, 2, 12, 1, 7]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨52322190183015372,[5, 6, 1, 7, 4, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t29043 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done (.branch (1,3) (.branch (1,2) (.branch (0,0) .done .done) .done) .done)) .done)
def c29131 : Cut := ⟨29131,[(14148475504056880,18864634005409174),(120262041784483484,141484755040568805),(0,14148475504056880),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
def f29131 : AnnotatedLeaf := [⟨⟨18998296245136320,[0, 2, 3, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨13186747450984423,[0, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20874254096670871,[0, 2, 3, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨18998296245136320,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t29131 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (2,3) .done (.branch (2,2) (.branch (0,0) .done .done) .done))) .done)
def cuts : List Cut := [c28478,c28708,c28755,c28885,c28973,c29001,c29043,c29131]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28478,t28478,c28478.box),(f28708,t28708,c28708.box),(f28755,t28755,c28755.box),(f28885,t28885,c28885.box),(f28973,t28973,c28973.box),(f29001,t29001,c29001.box),(f29043,t29043,c29043.box),(f29131,t29131,c29131.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28478 : FifthStrict.CornerKernel.rawCheck f28478 t28478 c28478.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28478 : StrictCut c28478 := physical c28478 f28478 t28478 check28478
theorem check28708 : FifthStrict.CornerKernel.rawCheck f28708 t28708 c28708.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28708 : StrictCut c28708 := physical c28708 f28708 t28708 check28708
theorem check28755 : FifthStrict.CornerKernel.rawCheck f28755 t28755 c28755.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28755 : StrictCut c28755 := physical c28755 f28755 t28755 check28755
theorem check28885 : FifthStrict.CornerKernel.rawCheck f28885 t28885 c28885.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28885 : StrictCut c28885 := physical c28885 f28885 t28885 check28885
theorem check28973 : FifthStrict.CornerKernel.rawCheck f28973 t28973 c28973.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28973 : StrictCut c28973 := physical c28973 f28973 t28973 check28973
theorem check29001 : FifthStrict.CornerKernel.rawCheck f29001 t29001 c29001.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29001 : StrictCut c29001 := physical c29001 f29001 t29001 check29001
theorem check29043 : FifthStrict.CornerKernel.rawCheck f29043 t29043 c29043.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29043 : StrictCut c29043 := physical c29043 f29043 t29043 check29043
theorem check29131 : FifthStrict.CornerKernel.rawCheck f29131 t29131 c29131.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29131 : StrictCut c29131 := physical c29131 f29131 t29131 check29131
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28478
  · exact area28708
  · exact area28755
  · exact area28885
  · exact area28973
  · exact area29001
  · exact area29043
  · exact area29131
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0849
