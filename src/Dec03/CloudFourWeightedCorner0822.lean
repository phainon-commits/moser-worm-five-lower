import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0822
def c28612 : Cut := ⟨28612,[(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8072702332061615,-7534522176590841),(-9518938776799475,-8839014578456656),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f28612 : AnnotatedLeaf := [⟨⟨30122480166803615,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7344261305293094,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨34590852565831225,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t28612 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) (.branch (1,3) (.branch (0,3) .done (.branch (2,1) .done .done)) .done) .done))
def c28635 : Cut := ⟨28635,[(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,14148475504056880),(-5439393586742557,-2719696793371279),(-8072702332061615,-7534522176590841),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f28635 : AnnotatedLeaf := [⟨⟨6956952962318330,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨21964724221273769,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨43135916854335836,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t28635 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,3) (.branch (2,3) (.branch (2,1) .done .done) .done) .done) .done))
def c28650 : Cut := ⟨28650,[(0,4716158501352293),(438602740625763297,442139859501777517),(0,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12310180294283116),(-20397725950284588,-19037877553598949),(12916323731298582,13992684042240130),(-5439393586742557,0),(0,8610882487532388)]⟩
def f28650 : AnnotatedLeaf := [⟨⟨19418289749233210,[8, 0, 6, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨28700855360925321,[8, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨23938448927769403,[8, 2, 1, 11, 7, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t28650 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (1,3) (.branch (0,1) (.branch (1,1) .done .done) .done) .done)) .done)
def c28911 : Cut := ⟨28911,[(0,9432317002704587),(81353734148327062,83122293586334172),(7074237752028440,14148475504056880),(-10878787173485114,-2719696793371279),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]⟩
def f28911 : AnnotatedLeaf := [⟨⟨27833516721050900,[7, 0, 2, 5, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19508059551649515,[9, 5, 10, 1, 4, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24716017765227520,[0, 2, 5, 10, 1, 6, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t28911 : CornerProof.Search := (.branch (0,1) .done (.branch (0,3) (.branch (1,0) .done (.branch (1,1) (.branch (2,3) .done .done) .done)) .done))
def c28942 : Cut := ⟨28942,[(61310060517579817,66026219018932111),(24759832132099540,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13992684042240132,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f28942 : AnnotatedLeaf := [⟨⟨7531212715411865,[2, 10, 1, 7, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5392104709791255,[0, 2, 10, 1, 11, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨59134276612724814,[0, 5, 6, 10, 1, 11, 7]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t28942 : CornerProof.Search := (.branch (2,0) (.branch (2,3) (.branch (1,1) .done (.branch (0,1) .done (.branch (1,0) .done .done))) .done) .done)
def c29148 : Cut := ⟨29148,[(61310060517579817,66026219018932111),(148558992792597245,162707468296654125),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-14401325540332982,-10763603109415486),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f29148 : AnnotatedLeaf := [⟨⟨19113914888555590,[4, 7, 2, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4023027356605223,[4, 2, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨48920651792767121,[4, 9, 8, 5, 10, 1, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t29148 : CornerProof.Search := (.branch (1,3) .done (.branch (2,3) .done (.branch (0,1) .done (.branch (1,1) (.branch (0,3) .done .done) .done))))
def c29370 : Cut := ⟨29370,[(61310060517579817,62489100142917890),(206921454246831877,207363594106333654),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6727251943384680,-6458161865649292),(5439393586742556,8159090380113834),(-8072702332061615,-7803612254326228),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f29370 : AnnotatedLeaf := [⟨⟨39359502145754590,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22425866522094683,[2, 8, 10, 1, 6, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10272225370078661,[2, 10, 3, 6, 12, 0, 8]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩]
def t29370 : CornerProof.Search := (.branch (2,1) (.branch (1,0) (.branch (0,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done)) .done) .done)
def c29741 : Cut := ⟨29741,[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f29741 : AnnotatedLeaf := [⟨⟨46339125219790787,[0, 6, 2, 7, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨10977875948947271,[0, 6, 2, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14740592869189877,[0, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t29741 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (0,3) (.branch (1,2) (.branch (0,0) .done .done) .done) .done) .done))
def cuts : List Cut := [c28612,c28635,c28650,c28911,c28942,c29148,c29370,c29741]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28612,t28612,c28612.box),(f28635,t28635,c28635.box),(f28650,t28650,c28650.box),(f28911,t28911,c28911.box),(f28942,t28942,c28942.box),(f29148,t29148,c29148.box),(f29370,t29370,c29370.box),(f29741,t29741,c29741.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28612 : FifthStrict.CornerKernel.rawCheck f28612 t28612 c28612.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28612 : StrictCut c28612 := physical c28612 f28612 t28612 check28612
theorem check28635 : FifthStrict.CornerKernel.rawCheck f28635 t28635 c28635.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28635 : StrictCut c28635 := physical c28635 f28635 t28635 check28635
theorem check28650 : FifthStrict.CornerKernel.rawCheck f28650 t28650 c28650.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28650 : StrictCut c28650 := physical c28650 f28650 t28650 check28650
theorem check28911 : FifthStrict.CornerKernel.rawCheck f28911 t28911 c28911.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28911 : StrictCut c28911 := physical c28911 f28911 t28911 check28911
theorem check28942 : FifthStrict.CornerKernel.rawCheck f28942 t28942 c28942.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28942 : StrictCut c28942 := physical c28942 f28942 t28942 check28942
theorem check29148 : FifthStrict.CornerKernel.rawCheck f29148 t29148 c29148.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29148 : StrictCut c29148 := physical c29148 f29148 t29148 check29148
theorem check29370 : FifthStrict.CornerKernel.rawCheck f29370 t29370 c29370.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29370 : StrictCut c29370 := physical c29370 f29370 t29370 check29370
theorem check29741 : FifthStrict.CornerKernel.rawCheck f29741 t29741 c29741.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29741 : StrictCut c29741 := physical c29741 f29741 t29741 check29741
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28612
  · exact area28635
  · exact area28650
  · exact area28911
  · exact area28942
  · exact area29148
  · exact area29370
  · exact area29741
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0822
