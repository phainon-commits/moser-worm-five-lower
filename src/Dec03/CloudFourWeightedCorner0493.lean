import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0493
def c26153 : Cut := ⟨26153,[(66026219018932111,75458536021636699),(38908307636156421,42445426512170641),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f26153 : AnnotatedLeaf := [⟨⟨25357643154180797,[0, 9, 5, 6, 1, 11, 7, 4]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13458256862439634,[2, 10, 1, 7, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨33241694021307504,[0, 5, 10, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t26153 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done (.branch (1,3) .done .done)) .done)
def c26164 : Cut := ⟨26164,[(16506554754733027,17685594380071100),(0,7074237752028440),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-1076360310941549,-538180155470775),(-21757574346970227,-16318180760227671),(78607629335975,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
def f26164 : AnnotatedLeaf := [⟨⟨38537968760326967,[8, 9, 2, 6, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27559417487608372,[9, 2, 6, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨5960207789992596,[8, 9, 2, 10, 1, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t26164 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) (.branch (0,0) .done .done) .done))
def c26165 : Cut := ⟨26165,[(16506554754733027,17685594380071100),(0,7074237752028440),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-538180155470775,0),(-21757574346970227,-16318180760227671),(427285679974224,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
def f26165 : AnnotatedLeaf := [⟨⟨38537968760326967,[8, 9, 2, 6, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27559417487608372,[9, 2, 6, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨5960207789992596,[8, 9, 2, 10, 1, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t26165 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) (.branch (0,0) .done .done) .done))
def c26225 : Cut := ⟨26225,[(66026219018932111,67205258644270184),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f26225 : AnnotatedLeaf := [⟨⟨19921794656949719,[0, 2, 1, 3, 7]⟩,.terminal⟩,⟨⟨13142174064464442,[0, 5, 1, 3, 7]⟩,.terminal⟩,⟨⟨38993625316513774,[0, 8, 5, 1, 3, 7]⟩,(.rotate 3 .terminal)⟩]
def t26225 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done .done) .done))
def c26230 : Cut := ⟨26230,[(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f26230 : AnnotatedLeaf := [⟨⟨9607454649574837,[0, 8, 5, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨39007725474457522,[5, 10, 1, 3, 7, 0, 8]⟩,(.rotate 3 .terminal)⟩,⟨⟨23442413913895575,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t26230 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done (.branch (1,0) .done .done)) .done)
def c26233 : Cut := ⟨26233,[(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f26233 : AnnotatedLeaf := [⟨⟨19921794656949719,[0, 2, 1, 3, 7]⟩,.terminal⟩,⟨⟨13142174064464442,[0, 5, 1, 3, 7]⟩,.terminal⟩,⟨⟨38993625316513774,[0, 8, 5, 1, 3, 7]⟩,(.rotate 3 .terminal)⟩]
def t26233 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)
def c26274 : Cut := ⟨26274,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]⟩
def f26274 : AnnotatedLeaf := [⟨⟨56714917600685876,[11, 5, 1, 7]⟩,.terminal⟩,⟨⟨13041487772142,[11, 0, 5, 3, 4]⟩,.terminal⟩,⟨⟨15329634949469917,[11, 0, 5, 1, 7]⟩,.terminal⟩]
def t26274 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done (.branch (2,3) .done .done)))
def c26295 : Cut := ⟨26295,[(62489100142917890,63078619955586927),(84890853024341283,86659412462348393),(4863538454519552,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(5099431487571146,5439393586742556),(-10225422953944712,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f26295 : AnnotatedLeaf := [⟨⟨17000380178116255,[0, 9, 5, 10, 1, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨34006544203127369,[0, 9, 8, 5, 10, 1, 7, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨21050669656684311,[0, 9, 8, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t26295 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done (.branch (2,3) .done .done)))
def cuts : List Cut := [c26153,c26164,c26165,c26225,c26230,c26233,c26274,c26295]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26153,t26153,c26153.box),(f26164,t26164,c26164.box),(f26165,t26165,c26165.box),(f26225,t26225,c26225.box),(f26230,t26230,c26230.box),(f26233,t26233,c26233.box),(f26274,t26274,c26274.box),(f26295,t26295,c26295.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26153 : FifthStrict.CornerKernel.rawCheck f26153 t26153 c26153.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26153 : StrictCut c26153 := physical c26153 f26153 t26153 check26153
theorem check26164 : FifthStrict.CornerKernel.rawCheck f26164 t26164 c26164.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26164 : StrictCut c26164 := physical c26164 f26164 t26164 check26164
theorem check26165 : FifthStrict.CornerKernel.rawCheck f26165 t26165 c26165.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26165 : StrictCut c26165 := physical c26165 f26165 t26165 check26165
theorem check26225 : FifthStrict.CornerKernel.rawCheck f26225 t26225 c26225.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26225 : StrictCut c26225 := physical c26225 f26225 t26225 check26225
theorem check26230 : FifthStrict.CornerKernel.rawCheck f26230 t26230 c26230.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26230 : StrictCut c26230 := physical c26230 f26230 t26230 check26230
theorem check26233 : FifthStrict.CornerKernel.rawCheck f26233 t26233 c26233.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26233 : StrictCut c26233 := physical c26233 f26233 t26233 check26233
theorem check26274 : FifthStrict.CornerKernel.rawCheck f26274 t26274 c26274.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26274 : StrictCut c26274 := physical c26274 f26274 t26274 check26274
theorem check26295 : FifthStrict.CornerKernel.rawCheck f26295 t26295 c26295.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26295 : StrictCut c26295 := physical c26295 f26295 t26295 check26295
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26153
  · exact area26164
  · exact area26165
  · exact area26225
  · exact area26230
  · exact area26233
  · exact area26274
  · exact area26295
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0493
