import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0148
def c8600 : Cut := ⟨8600,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f8600 : AnnotatedLeaf := [⟨⟨19337048434253438,[9, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨9145930083217551,[9, 2, 1, 11, 7, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨5791660609967052,[0, 5, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12500475537053216,[0, 5, 6, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨25282479373436676,[0, 5, 6, 10, 1, 7, 4]⟩,.terminal⟩]
def t8600 : CornerProof.Search := (.branch (1,0) .done .done)
def c8601 : Cut := ⟨8601,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f8601 : AnnotatedLeaf := [⟨⟨19337048434253438,[9, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨9145930083217551,[9, 2, 1, 11, 7, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨5791660609967052,[0, 5, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12500475537053216,[0, 5, 6, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨25282479373436676,[0, 5, 6, 10, 1, 7, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t8601 : CornerProof.Search := (.branch (1,0) .done .done)
def c8602 : Cut := ⟨8602,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f8602 : AnnotatedLeaf := [⟨⟨19337048434253438,[9, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨9145930083217551,[9, 2, 1, 11, 7, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨5791660609967052,[0, 5, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12500475537053216,[0, 5, 6, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨25282479373436676,[0, 5, 6, 10, 1, 7, 4]⟩,.terminal⟩]
def t8602 : CornerProof.Search := (.branch (1,0) .done .done)
def c8906 : Cut := ⟨8906,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-8476337448664696),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f8906 : AnnotatedLeaf := [⟨⟨6256098326992202,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨1072565326766512,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17598194008032294,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨391989637021021,[0, 9, 6, 2, 7, 1, 11, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨46738746739115905,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 4]⟩,(.cut 4 10 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t8906 : CornerProof.Search := (.branch (0,3) .done .done)
def c8986 : Cut := ⟨8986,[(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f8986 : AnnotatedLeaf := [⟨⟨24118560630881982,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨21311316457635251,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨15919655555957336,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4174845064963325,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6533216328490040,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t8986 : CornerProof.Search := (.branch (1,3) .done .done)
def c9323 : Cut := ⟨9323,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f9323 : AnnotatedLeaf := [⟨⟨6286338442995625,[4, 9, 6, 2, 1, 11, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3879493817428442,[4, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19495437150844297,[2, 7, 1, 8, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27535654334246544,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14860670292413026,[4, 0, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t9323 : CornerProof.Search := (.branch (0,3) .done .done)
def c9410 : Cut := ⟨9410,[(7074237752028440,9432317002704587),(431528502873734856,433297062311741966),(0,14148475504056880),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,6458161865649291)]⟩
def f9410 : AnnotatedLeaf := [⟨⟨22756297860540272,[8, 0, 2, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8056373216561491,[0, 6, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7117997793883021,[0, 6, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6809665726895331,[0, 2, 6, 10, 1, 11, 7, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨27317259440047819,[8, 9, 6, 10, 1, 11, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t9410 : CornerProof.Search := (.branch (1,0) .done .done)
def c9549 : Cut := ⟨9549,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(10878787173485113,16318180760227669),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f9549 : AnnotatedLeaf := [⟨⟨8552891904944950,[0, 9, 6, 2, 7, 1, 3, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨12266135810503372,[0, 9, 6, 2, 7, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨20720185160784992,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19439238856793365,[2, 7, 10, 1, 3, 5, 0, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨11079142304901255,[0, 9, 6, 2, 7, 11, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t9549 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c8600,c8601,c8602,c8906,c8986,c9323,c9410,c9549]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f8600,t8600,c8600.box),(f8601,t8601,c8601.box),(f8602,t8602,c8602.box),(f8906,t8906,c8906.box),(f8986,t8986,c8986.box),(f9323,t9323,c9323.box),(f9410,t9410,c9410.box),(f9549,t9549,c9549.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check8600 : FifthStrict.CornerKernel.rawCheck f8600 t8600 c8600.box = true := check_of_batch batchCheckOK 0 rfl
theorem area8600 : StrictCut c8600 := physical c8600 f8600 t8600 check8600
theorem check8601 : FifthStrict.CornerKernel.rawCheck f8601 t8601 c8601.box = true := check_of_batch batchCheckOK 1 rfl
theorem area8601 : StrictCut c8601 := physical c8601 f8601 t8601 check8601
theorem check8602 : FifthStrict.CornerKernel.rawCheck f8602 t8602 c8602.box = true := check_of_batch batchCheckOK 2 rfl
theorem area8602 : StrictCut c8602 := physical c8602 f8602 t8602 check8602
theorem check8906 : FifthStrict.CornerKernel.rawCheck f8906 t8906 c8906.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8906 : StrictCut c8906 := physical c8906 f8906 t8906 check8906
theorem check8986 : FifthStrict.CornerKernel.rawCheck f8986 t8986 c8986.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8986 : StrictCut c8986 := physical c8986 f8986 t8986 check8986
theorem check9323 : FifthStrict.CornerKernel.rawCheck f9323 t9323 c9323.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9323 : StrictCut c9323 := physical c9323 f9323 t9323 check9323
theorem check9410 : FifthStrict.CornerKernel.rawCheck f9410 t9410 c9410.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9410 : StrictCut c9410 := physical c9410 f9410 t9410 check9410
theorem check9549 : FifthStrict.CornerKernel.rawCheck f9549 t9549 c9549.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9549 : StrictCut c9549 := physical c9549 f9549 t9549 check9549
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area8600
  · exact area8601
  · exact area8602
  · exact area8906
  · exact area8986
  · exact area9323
  · exact area9410
  · exact area9549
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0148
