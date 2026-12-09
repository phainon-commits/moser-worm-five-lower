import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0466
def c30952 : Cut := ⟨30952,[(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(5381801554707742,6458161865649291),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]⟩
def f30952 : AnnotatedLeaf := [⟨⟨25301983634760487,[0, 9, 8, 2, 3, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨46755610403167448,[0, 9, 8, 2, 3, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def t30952 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) (.branch (1,0) .done .done) .done))
def c31113 : Cut := ⟨31113,[(0,9432317002704587),(316572139403272702,318340698841279812),(10611356628042660,12379916066049770),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(10763603109415485,14398696879302479),(-7479166181771017,-6799241983428197),(1076360310941548,1614540466412322)]⟩
def f31113 : AnnotatedLeaf := [⟨⟨58388892972100533,[5, 12, 9, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13668701065827402,[5, 12, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t31113 : CornerProof.Search := (.branch (2,3) (.branch (1,0) (.branch (1,1) .done .done) .done) .done)
def c31149 : Cut := ⟨31149,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-2152720621883098,-1076360310941549),(-13598483966856393,-10878787173485114),(-4305441243766195,-1002113607196748),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]⟩
def f31149 : AnnotatedLeaf := [⟨⟨48359994207584937,[9, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23697599830342998,[2, 7, 1, 4, 12, 9, 6]⟩,(.rotate 3 .terminal)⟩]
def t31149 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) (.branch (1,0) .done .done) .done))
def c31164 : Cut := ⟨31164,[(66026219018932111,68384298269608258),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-6799241983428197,-4079545190056918),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f31164 : AnnotatedLeaf := [⟨⟨48519487278862021,[0, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23538106759065914,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t31164 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (1,1) .done .done) .done))
def c31192 : Cut := ⟨31192,[(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-4305441243766195,0)]⟩
def f31192 : AnnotatedLeaf := [⟨⟨30233217989090727,[0, 2, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨41824376048837208,[0, 9, 2, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31192 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) (.branch (1,1) .done .done) .done))
def c31408 : Cut := ⟨31408,[(66026219018932111,75458536021636699),(318340698841279812,332489174345336692),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-12916323731298583,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f31408 : AnnotatedLeaf := [⟨⟨34126583541889816,[7, 3, 11, 0, 9, 6]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨37931010496038119,[0, 9, 2, 10, 11, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t31408 : CornerProof.Search := (.branch (2,3) (.branch (0,1) .done (.branch (0,3) .done .done)) .done)
def c31425 : Cut := ⟨31425,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,-2639106499335349),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f31425 : AnnotatedLeaf := [⟨⟨53243701750788363,[0, 2, 1, 8, 5, 10]⟩,(.rotate 1 .terminal)⟩,⟨⟨18813892287139572,[2, 12, 1, 5, 10, 0]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t31425 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done)
def c31472 : Cut := ⟨31472,[(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,16318180760227669),(-12916323731298583,-4449134174340987),(0,2719696793371278),(0,2152720621883097)]⟩
def f31472 : AnnotatedLeaf := [⟨⟨43901813346427676,[0, 2, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨28155780691500259,[0, 2, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t31472 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done (.branch (0,0) .done .done)) .done)
def cuts : List Cut := [c30952,c31113,c31149,c31164,c31192,c31408,c31425,c31472]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30952,t30952,c30952.box),(f31113,t31113,c31113.box),(f31149,t31149,c31149.box),(f31164,t31164,c31164.box),(f31192,t31192,c31192.box),(f31408,t31408,c31408.box),(f31425,t31425,c31425.box),(f31472,t31472,c31472.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30952 : FifthStrict.CornerKernel.rawCheck f30952 t30952 c30952.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30952 : StrictCut c30952 := physical c30952 f30952 t30952 check30952
theorem check31113 : FifthStrict.CornerKernel.rawCheck f31113 t31113 c31113.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31113 : StrictCut c31113 := physical c31113 f31113 t31113 check31113
theorem check31149 : FifthStrict.CornerKernel.rawCheck f31149 t31149 c31149.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31149 : StrictCut c31149 := physical c31149 f31149 t31149 check31149
theorem check31164 : FifthStrict.CornerKernel.rawCheck f31164 t31164 c31164.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31164 : StrictCut c31164 := physical c31164 f31164 t31164 check31164
theorem check31192 : FifthStrict.CornerKernel.rawCheck f31192 t31192 c31192.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31192 : StrictCut c31192 := physical c31192 f31192 t31192 check31192
theorem check31408 : FifthStrict.CornerKernel.rawCheck f31408 t31408 c31408.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31408 : StrictCut c31408 := physical c31408 f31408 t31408 check31408
theorem check31425 : FifthStrict.CornerKernel.rawCheck f31425 t31425 c31425.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31425 : StrictCut c31425 := physical c31425 f31425 t31425 check31425
theorem check31472 : FifthStrict.CornerKernel.rawCheck f31472 t31472 c31472.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31472 : StrictCut c31472 := physical c31472 f31472 t31472 check31472
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30952
  · exact area31113
  · exact area31149
  · exact area31164
  · exact area31192
  · exact area31408
  · exact area31425
  · exact area31472
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0466
