import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0199
def c253 : Cut := ⟨253,[(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-10122378432742653),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f253 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 5, 2, 1, 11, 7, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t253 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) (.branch (2,1) (.branch (0,0) (.branch (0,1) .done (.branch (2,3) .done .done)) .done) .done) .done))
def c255 : Cut := ⟨255,[(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13504146525029907,-12916323731298583),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]⟩
def f255 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 9, 2, 1, 7]⟩,.terminal⟩]
def t255 : CornerProof.Search := (.branch (1,1) (.branch (2,0) .done (.branch (1,3) (.branch (2,1) .done (.branch (0,1) .done (.branch (2,3) .done .done))) .done)) .done)
def c302 : Cut := ⟨302,[(16506554754733027,17685594380071100),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(3229080932824645,3767261088295419),(-21757574346970227,-16318180760227671),(8610882487532388,10168598335286402),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]⟩
def f302 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 1, 6, 7, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t302 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done (.branch (0,1) .done (.branch (1,3) .done .done))) .done)) .done)
def c422 : Cut := ⟨422,[(16506554754733027,17685594380071100),(0,14148475504056880),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-3229080932824647,-2690900777353873),(-21757574346970227,-16318180760227671),(-2626628285775802,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]⟩
def f422 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 6, 1, 4, 10, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t422 : CornerProof.Search := (.branch (1,1) .done (.branch (2,0) .done (.branch (1,3) .done (.branch (1,0) (.branch (2,1) (.branch (2,3) .done .done) .done) .done))))
def c461 : Cut := ⟨461,[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-7613565033794805,-4305441243766195),(10878787173485113,16318180760227669),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-8610882487532389,-4305441243766195)]⟩
def f461 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 11, 2, 5, 12, 9, 1, 3, 7]⟩,(.cut 0 5 true (.side 11 true) (.cut 1 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t461 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) (.branch (0,0) .done (.branch (0,1) .done (.branch (2,0) (.branch (1,0) .done .done) .done))) .done))
def c467 : Cut := ⟨467,[(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-2496839588546566),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f467 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t467 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,3) (.branch (1,0) (.branch (0,0) .done (.branch (2,0) .done .done)) .done) .done)) .done)
def c503 : Cut := ⟨503,[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-2152720621883098,-1614540466412324),(-21757574346970227,-16318180760227671),(-2103157246975990,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f503 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 5, 1, 4, 9]⟩,.terminal⟩]
def t503 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (2,0) .done (.branch (1,0) (.branch (0,0) .done (.branch (2,1) .done .done)) .done))))
def c526 : Cut := ⟨526,[(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,6996342021120065),(-16318180760227671,-13598483966856393),(6043998594125314,8610882487532388),(-5439393586742557,0),(-2550304882170828,0)]⟩
def f526 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 4, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t526 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) .done (.branch (2,3) .done (.branch (0,0) (.branch (1,0) .done (.branch (1,3) .done .done)) .done))))
def cuts : List Cut := [c253,c255,c302,c422,c461,c467,c503,c526]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f253,t253,c253.box),(f255,t255,c255.box),(f302,t302,c302.box),(f422,t422,c422.box),(f461,t461,c461.box),(f467,t467,c467.box),(f503,t503,c503.box),(f526,t526,c526.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check253 : FifthStrict.CornerKernel.rawCheck f253 t253 c253.box = true := check_of_batch batchCheckOK 0 rfl
theorem area253 : StrictCut c253 := physical c253 f253 t253 check253
theorem check255 : FifthStrict.CornerKernel.rawCheck f255 t255 c255.box = true := check_of_batch batchCheckOK 1 rfl
theorem area255 : StrictCut c255 := physical c255 f255 t255 check255
theorem check302 : FifthStrict.CornerKernel.rawCheck f302 t302 c302.box = true := check_of_batch batchCheckOK 2 rfl
theorem area302 : StrictCut c302 := physical c302 f302 t302 check302
theorem check422 : FifthStrict.CornerKernel.rawCheck f422 t422 c422.box = true := check_of_batch batchCheckOK 3 rfl
theorem area422 : StrictCut c422 := physical c422 f422 t422 check422
theorem check461 : FifthStrict.CornerKernel.rawCheck f461 t461 c461.box = true := check_of_batch batchCheckOK 4 rfl
theorem area461 : StrictCut c461 := physical c461 f461 t461 check461
theorem check467 : FifthStrict.CornerKernel.rawCheck f467 t467 c467.box = true := check_of_batch batchCheckOK 5 rfl
theorem area467 : StrictCut c467 := physical c467 f467 t467 check467
theorem check503 : FifthStrict.CornerKernel.rawCheck f503 t503 c503.box = true := check_of_batch batchCheckOK 6 rfl
theorem area503 : StrictCut c503 := physical c503 f503 t503 check503
theorem check526 : FifthStrict.CornerKernel.rawCheck f526 t526 c526.box = true := check_of_batch batchCheckOK 7 rfl
theorem area526 : StrictCut c526 := physical c526 f526 t526 check526
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area253
  · exact area255
  · exact area302
  · exact area422
  · exact area461
  · exact area467
  · exact area503
  · exact area526
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0199
