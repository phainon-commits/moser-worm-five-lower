import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0021
def c25781 : Cut := ⟨25781,[(66026219018932111,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f25781 : AnnotatedLeaf := [⟨⟨52575086973815398,[0, 9, 6, 2, 10, 1, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19482507064112537,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t25781 : CornerProof.Search := (.branch (0,3) .done .done)
def c25783 : Cut := ⟨25783,[(66026219018932111,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]⟩
def f25783 : AnnotatedLeaf := [⟨⟨52575086973815398,[0, 9, 6, 2, 10, 1, 4]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19482507064112537,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t25783 : CornerProof.Search := (.branch (0,3) .done .done)
def c25970 : Cut := ⟨25970,[(11790396253380733,14148475504056880),(431528502873734856,445676978377791737),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-19037877553598949,-10878787173485114),(12916323731298582,16427451057554605),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]⟩
def f25970 : AnnotatedLeaf := [⟨⟨22877272977269946,[4, 12, 9, 2, 6, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨49180321060657989,[8, 9, 2, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t25970 : CornerProof.Search := (.branch (1,0) .done .done)
def c25999 : Cut := ⟨25999,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(0,1359848396685639),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f25999 : AnnotatedLeaf := [⟨⟨13734821762634951,[0, 6, 2, 10, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨58322772275292984,[0, 6, 2, 10, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩]
def t25999 : CornerProof.Search := (.branch (2,0) .done .done)
def c26122 : Cut := ⟨26122,[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f26122 : AnnotatedLeaf := [⟨⟨26037906689748340,[4, 0, 6, 2, 12, 1, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨46019687348179595,[2, 7, 12, 1, 10, 11, 0, 6]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩]
def t26122 : CornerProof.Search := (.branch (2,3) .done .done)
def c26305 : Cut := ⟨26305,[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-13992684042240132,-13454503886769358),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583)]⟩
def f26305 : AnnotatedLeaf := [⟨⟨25960958042399900,[5, 9, 1, 4, 0, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨46096635995528035,[0, 5, 9, 1, 7, 10]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩]
def t26305 : CornerProof.Search := (.branch (1,0) .done .done)
def c26306 : Cut := ⟨26306,[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-13454503886769358,-12916323731298583),(-10878787173485114,-5439393586742557),(-17205498693786655,-12916323731298583)]⟩
def f26306 : AnnotatedLeaf := [⟨⟨25960958042399900,[5, 9, 1, 4, 0, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨46096635995528035,[0, 5, 9, 1, 7, 10]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩]
def t26306 : CornerProof.Search := (.branch (1,0) .done .done)
def c26532 : Cut := ⟨26532,[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291)]⟩
def f26532 : AnnotatedLeaf := [⟨⟨38213636520755937,[0, 9, 8, 5, 3, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨33843957517171998,[0, 9, 8, 5, 3, 11, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩]
def t26532 : CornerProof.Search := (.branch (1,1) .done .done)
def cuts : List Cut := [c25781,c25783,c25970,c25999,c26122,c26305,c26306,c26532]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f25781,t25781,c25781.box),(f25783,t25783,c25783.box),(f25970,t25970,c25970.box),(f25999,t25999,c25999.box),(f26122,t26122,c26122.box),(f26305,t26305,c26305.box),(f26306,t26306,c26306.box),(f26532,t26532,c26532.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check25781 : FifthStrict.CornerKernel.rawCheck f25781 t25781 c25781.box = true := check_of_batch batchCheckOK 0 rfl
theorem area25781 : StrictCut c25781 := physical c25781 f25781 t25781 check25781
theorem check25783 : FifthStrict.CornerKernel.rawCheck f25783 t25783 c25783.box = true := check_of_batch batchCheckOK 1 rfl
theorem area25783 : StrictCut c25783 := physical c25783 f25783 t25783 check25783
theorem check25970 : FifthStrict.CornerKernel.rawCheck f25970 t25970 c25970.box = true := check_of_batch batchCheckOK 2 rfl
theorem area25970 : StrictCut c25970 := physical c25970 f25970 t25970 check25970
theorem check25999 : FifthStrict.CornerKernel.rawCheck f25999 t25999 c25999.box = true := check_of_batch batchCheckOK 3 rfl
theorem area25999 : StrictCut c25999 := physical c25999 f25999 t25999 check25999
theorem check26122 : FifthStrict.CornerKernel.rawCheck f26122 t26122 c26122.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26122 : StrictCut c26122 := physical c26122 f26122 t26122 check26122
theorem check26305 : FifthStrict.CornerKernel.rawCheck f26305 t26305 c26305.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26305 : StrictCut c26305 := physical c26305 f26305 t26305 check26305
theorem check26306 : FifthStrict.CornerKernel.rawCheck f26306 t26306 c26306.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26306 : StrictCut c26306 := physical c26306 f26306 t26306 check26306
theorem check26532 : FifthStrict.CornerKernel.rawCheck f26532 t26532 c26532.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26532 : StrictCut c26532 := physical c26532 f26532 t26532 check26532
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area25781
  · exact area25783
  · exact area25970
  · exact area25999
  · exact area26122
  · exact area26305
  · exact area26306
  · exact area26532
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0021
