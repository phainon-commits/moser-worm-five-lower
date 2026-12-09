import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0478
def c7093 : Cut := ⟨7093,[(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(0,7074237752028440),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f7093 : AnnotatedLeaf := [⟨⟨15984163619729971,[8, 9, 2, 10, 1, 7]⟩,.terminal⟩,⟨⟨11226061830421879,[9, 0, 2, 1, 11, 7, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨44847368587776084,[9, 0, 2, 6, 1, 4, 12]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩]
def t7093 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) .done (.branch (2,1) .done .done)))
def c7286 : Cut := ⟨7286,[(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f7286 : AnnotatedLeaf := [⟨⟨1542803096322299,[5, 12, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10128061903414800,[0, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨60386729038190835,[0, 7, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t7286 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) (.branch (2,0) .done .done) .done))
def c7324 : Cut := ⟨7324,[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-15736900075459050,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7324 : AnnotatedLeaf := [⟨⟨31627859647259158,[2, 7, 10, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5191963589429406,[2, 7, 10, 1, 12, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨35237770801239370,[2, 7, 10, 1, 4, 0, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t7324 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))
def c7760 : Cut := ⟨7760,[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,28296951008113761),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(-8610882487532389,0)]⟩
def f7760 : AnnotatedLeaf := [⟨⟨44332533939852094,[0, 2, 5, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20696165626503577,[0, 2, 5, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7028894471572263,[0, 2, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t7760 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (0,0) .done .done)))
def c7976 : Cut := ⟨7976,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f7976 : AnnotatedLeaf := [⟨⟨2209724808065749,[6, 2, 7, 1, 11, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8905693019056455,[6, 2, 7, 1, 11, 3, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨60942176210805730,[6, 2, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t7976 : CornerProof.Search := (.branch (1,3) (.branch (2,1) .done (.branch (1,0) .done .done)) .done)
def c8071 : Cut := ⟨8071,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-8476337448664696),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f8071 : AnnotatedLeaf := [⟨⟨19905635381198743,[0, 9, 6, 2, 7, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2816573688926848,[0, 9, 6, 2, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨49335384967802344,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩]
def t8071 : CornerProof.Search := (.branch (0,3) (.branch (2,0) .done (.branch (2,1) .done .done)) .done)
def c8078 : Cut := ⟨8078,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8476337448664696,-8341792409797002),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f8078 : AnnotatedLeaf := [⟨⟨46045439147021682,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨888899813920899,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨25123255076985354,[6, 2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩]
def t8078 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) .done (.branch (2,3) .done .done)))
def c8250 : Cut := ⟨8250,[(0,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f8250 : AnnotatedLeaf := [⟨⟨18558390254027105,[0, 8, 10, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18716625704115445,[0, 8, 3, 6, 4, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨34782578079785385,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t8250 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (2,0) .done .done) .done))
def cuts : List Cut := [c7093,c7286,c7324,c7760,c7976,c8071,c8078,c8250]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f7093,t7093,c7093.box),(f7286,t7286,c7286.box),(f7324,t7324,c7324.box),(f7760,t7760,c7760.box),(f7976,t7976,c7976.box),(f8071,t8071,c8071.box),(f8078,t8078,c8078.box),(f8250,t8250,c8250.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check7093 : FifthStrict.CornerKernel.rawCheck f7093 t7093 c7093.box = true := check_of_batch batchCheckOK 0 rfl
theorem area7093 : StrictCut c7093 := physical c7093 f7093 t7093 check7093
theorem check7286 : FifthStrict.CornerKernel.rawCheck f7286 t7286 c7286.box = true := check_of_batch batchCheckOK 1 rfl
theorem area7286 : StrictCut c7286 := physical c7286 f7286 t7286 check7286
theorem check7324 : FifthStrict.CornerKernel.rawCheck f7324 t7324 c7324.box = true := check_of_batch batchCheckOK 2 rfl
theorem area7324 : StrictCut c7324 := physical c7324 f7324 t7324 check7324
theorem check7760 : FifthStrict.CornerKernel.rawCheck f7760 t7760 c7760.box = true := check_of_batch batchCheckOK 3 rfl
theorem area7760 : StrictCut c7760 := physical c7760 f7760 t7760 check7760
theorem check7976 : FifthStrict.CornerKernel.rawCheck f7976 t7976 c7976.box = true := check_of_batch batchCheckOK 4 rfl
theorem area7976 : StrictCut c7976 := physical c7976 f7976 t7976 check7976
theorem check8071 : FifthStrict.CornerKernel.rawCheck f8071 t8071 c8071.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8071 : StrictCut c8071 := physical c8071 f8071 t8071 check8071
theorem check8078 : FifthStrict.CornerKernel.rawCheck f8078 t8078 c8078.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8078 : StrictCut c8078 := physical c8078 f8078 t8078 check8078
theorem check8250 : FifthStrict.CornerKernel.rawCheck f8250 t8250 c8250.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8250 : StrictCut c8250 := physical c8250 f8250 t8250 check8250
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7093
  · exact area7286
  · exact area7324
  · exact area7760
  · exact area7976
  · exact area8071
  · exact area8078
  · exact area8250
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0478
