import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0053
def c17795 : Cut := ⟨17795,[(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(1768559438007110,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f17795 : AnnotatedLeaf := [⟨⟨19127737985050262,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20106627429688586,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨32823228623189086,[0, 9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t17795 : CornerProof.Search := (.branch (0,3) .done .done)
def c17893 : Cut := ⟨17893,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-8610882487532389,-7534522176590841),(12238635570170752,12918559768513571),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-1076360310941549)]⟩
def f17893 : AnnotatedLeaf := [⟨⟨1085020048477838,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20517234658946792,[0, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨50455339330503304,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17893 : CornerProof.Search := (.branch (1,3) .done .done)
def c17900 : Cut := ⟨17900,[(70742377520284405,73100456770960552),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-13598483966856393,-10878787173485114),(-16344083303556484,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]⟩
def f17900 : AnnotatedLeaf := [⟨⟨28240766743186051,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14264421169956922,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨29552406124784961,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩]
def t17900 : CornerProof.Search := (.branch (1,1) .done .done)
def c17941 : Cut := ⟨17941,[(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,0),(2152720621883097,4305441243766194)]⟩
def f17941 : AnnotatedLeaf := [⟨⟨13027703730863760,[6, 7, 1, 10, 11, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨39912481778119250,[6, 7, 1, 9, 8, 10, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19117408528944925,[4, 5, 2, 1, 8]⟩,.terminal⟩]
def t17941 : CornerProof.Search := (.branch (2,1) .done .done)
def c18019 : Cut := ⟨18019,[(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(1768559438007110,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]⟩
def f18019 : AnnotatedLeaf := [⟨⟨29984313693403560,[2, 5, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7364676590778326,[2, 8, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨34708603753746048,[2, 10, 1, 6, 4, 7, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t18019 : CornerProof.Search := (.branch (1,0) .done .done)
def c18032 : Cut := ⟨18032,[(16506554754733027,17685594380071100),(141484755040568805,148558992792597245),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-1076360310941549,-538180155470775),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
def f18032 : AnnotatedLeaf := [⟨⟨29853001698636364,[2, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17022510595455157,[2, 10, 1, 4, 7, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25182081743836413,[8, 1, 4, 7, 9]⟩,.terminal⟩]
def t18032 : CornerProof.Search := (.branch (1,0) .done .done)
def c18033 : Cut := ⟨18033,[(16506554754733027,17685594380071100),(141484755040568805,148558992792597245),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-538180155470775,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
def f18033 : AnnotatedLeaf := [⟨⟨29853001698636364,[2, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17022510595455157,[2, 10, 1, 4, 7, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25182081743836413,[8, 1, 4, 7, 9]⟩,.terminal⟩]
def t18033 : CornerProof.Search := (.branch (1,0) .done .done)
def c18037 : Cut := ⟨18037,[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f18037 : AnnotatedLeaf := [⟨⟨41433552417570857,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19762316809587293,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10861724810769785,[0, 9, 2, 5, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩]
def t18037 : CornerProof.Search := (.branch (0,1) .done .done)
def cuts : List Cut := [c17795,c17893,c17900,c17941,c18019,c18032,c18033,c18037]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17795,t17795,c17795.box),(f17893,t17893,c17893.box),(f17900,t17900,c17900.box),(f17941,t17941,c17941.box),(f18019,t18019,c18019.box),(f18032,t18032,c18032.box),(f18033,t18033,c18033.box),(f18037,t18037,c18037.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17795 : FifthStrict.CornerKernel.rawCheck f17795 t17795 c17795.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17795 : StrictCut c17795 := physical c17795 f17795 t17795 check17795
theorem check17893 : FifthStrict.CornerKernel.rawCheck f17893 t17893 c17893.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17893 : StrictCut c17893 := physical c17893 f17893 t17893 check17893
theorem check17900 : FifthStrict.CornerKernel.rawCheck f17900 t17900 c17900.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17900 : StrictCut c17900 := physical c17900 f17900 t17900 check17900
theorem check17941 : FifthStrict.CornerKernel.rawCheck f17941 t17941 c17941.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17941 : StrictCut c17941 := physical c17941 f17941 t17941 check17941
theorem check18019 : FifthStrict.CornerKernel.rawCheck f18019 t18019 c18019.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18019 : StrictCut c18019 := physical c18019 f18019 t18019 check18019
theorem check18032 : FifthStrict.CornerKernel.rawCheck f18032 t18032 c18032.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18032 : StrictCut c18032 := physical c18032 f18032 t18032 check18032
theorem check18033 : FifthStrict.CornerKernel.rawCheck f18033 t18033 c18033.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18033 : StrictCut c18033 := physical c18033 f18033 t18033 check18033
theorem check18037 : FifthStrict.CornerKernel.rawCheck f18037 t18037 c18037.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18037 : StrictCut c18037 := physical c18037 f18037 t18037 check18037
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17795
  · exact area17893
  · exact area17900
  · exact area17941
  · exact area18019
  · exact area18032
  · exact area18033
  · exact area18037
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0053
