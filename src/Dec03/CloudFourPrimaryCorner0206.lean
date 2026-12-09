import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0206
def c30132 : Cut := ⟨30132,[(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-19037877553598949,-13598483966856393),(12916323731298582,15680254880209894),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]⟩
def f30132 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 6, 1, 7, 4, 8, 12]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩]
def t30132 : CornerProof.Search := (.branch (1,3) (.branch (2,0) .done (.branch (1,0) (.branch (2,1) (.branch (0,0) (.branch (2,3) .done .done) .done) .done) .done)) .done)
def c31997 : Cut := ⟨31997,[(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-8072702332061615),(1359848396685639,4079545190056917),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f31997 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t31997 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done (.branch (0,3) .done (.branch (2,0) .done .done))) .done)))
def c32031 : Cut := ⟨32031,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,10611356628042660),(16318180760227669,17678029156913308),(-11301783264886261,-10763603109415486),(10878787173485113,13598483966856391),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f32031 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t32031 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) .done (.branch (0,0) (.branch (1,1) .done (.branch (1,0) (.branch (1,3) .done .done) .done)) .done)))
def c32098 : Cut := ⟨32098,[(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-13615561256355411,-10828722277723501),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]⟩
def f32098 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 5, 2, 6, 1, 11, 7, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t32098 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done (.branch (2,0) .done (.branch (2,1) (.branch (1,0) (.branch (1,1) .done .done) .done) .done))) .done)
def c32883 : Cut := ⟨32883,[(0,2358079250676146),(309497901651244261,311266461089251372),(0,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-10878787173485114,-9518938776799475),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f32883 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 7, 10, 1, 11, 5, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t32883 : CornerProof.Search := (.branch (2,1) (.branch (0,0) .done (.branch (0,3) (.branch (1,0) (.branch (1,3) .done (.branch (0,1) .done .done)) .done) .done)) .done)
def c3848 : Cut := ⟨3848,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4196760377558490,-2152720621883098)]⟩
def f3848 : AnnotatedLeaf := [⟨⟨5406142184190720,[6, 2, 10, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨66651451853737216,[6, 2, 7, 1, 8, 5, 0]⟩,.terminal⟩]
def t3848 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,1) .done (.branch (2,3) .done (.branch (2,0) (.branch (1,3) .done .done) .done)))) .done)
def c4413 : Cut := ⟨4413,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-1076360310941549)]⟩
def f4413 : AnnotatedLeaf := [⟨⟨23942148999398656,[7, 1, 3, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨48115445038529280,[0, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩]
def t4413 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (1,0) (.branch (1,3) (.branch (0,0) .done (.branch (1,1) .done .done)) .done) .done) .done))
def c5000 : Cut := ⟨5000,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f5000 : AnnotatedLeaf := [⟨⟨38990649350840320,[6, 2, 7, 1, 8, 12, 0]⟩,.terminal⟩,⟨⟨33066944687087616,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩]
def t5000 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (1,0) .done (.branch (1,1) .done (.branch (0,1) (.branch (0,0) .done .done) .done))) .done))
def cuts : List Cut := [c30132,c31997,c32031,c32098,c32883,c3848,c4413,c5000]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30132,t30132,c30132.box),(f31997,t31997,c31997.box),(f32031,t32031,c32031.box),(f32098,t32098,c32098.box),(f32883,t32883,c32883.box),(f3848,t3848,c3848.box),(f4413,t4413,c4413.box),(f5000,t5000,c5000.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30132 : FifthStrict.CornerKernel.rawCheck f30132 t30132 c30132.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30132 : StrictCut c30132 := physical c30132 f30132 t30132 check30132
theorem check31997 : FifthStrict.CornerKernel.rawCheck f31997 t31997 c31997.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31997 : StrictCut c31997 := physical c31997 f31997 t31997 check31997
theorem check32031 : FifthStrict.CornerKernel.rawCheck f32031 t32031 c32031.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32031 : StrictCut c32031 := physical c32031 f32031 t32031 check32031
theorem check32098 : FifthStrict.CornerKernel.rawCheck f32098 t32098 c32098.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32098 : StrictCut c32098 := physical c32098 f32098 t32098 check32098
theorem check32883 : FifthStrict.CornerKernel.rawCheck f32883 t32883 c32883.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32883 : StrictCut c32883 := physical c32883 f32883 t32883 check32883
theorem check3848 : FifthStrict.CornerKernel.rawCheck f3848 t3848 c3848.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3848 : StrictCut c3848 := physical c3848 f3848 t3848 check3848
theorem check4413 : FifthStrict.CornerKernel.rawCheck f4413 t4413 c4413.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4413 : StrictCut c4413 := physical c4413 f4413 t4413 check4413
theorem check5000 : FifthStrict.CornerKernel.rawCheck f5000 t5000 c5000.box = true := check_of_batch batchCheckOK 7 rfl
theorem area5000 : StrictCut c5000 := physical c5000 f5000 t5000 check5000
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30132
  · exact area31997
  · exact area32031
  · exact area32098
  · exact area32883
  · exact area3848
  · exact area4413
  · exact area5000
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0206
