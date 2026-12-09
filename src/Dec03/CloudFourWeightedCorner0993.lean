import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0993
def c28645 : Cut := ⟨28645,[(0,9432317002704587),(431528502873734856,438602740625763297),(0,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,0),(2152720621883097,6458161865649291)]⟩
def f28645 : AnnotatedLeaf := [⟨⟨27422150365039505,[4, 0, 6, 10, 1, 11, 7]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13237835852811750,[0, 6, 10, 1, 11, 7, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11332395276388610,[8, 0, 6, 1, 11, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨20065212543688069,[8, 9, 6, 1, 7]⟩,.terminal⟩]
def t28645 : CornerProof.Search := (.branch (1,3) (.branch (0,0) .done (.branch (0,3) (.branch (1,0) (.branch (0,1) (.branch (2,2) (.branch (1,1) .done .done) .done) .done) .done) .done)) .done)
def c28892 : Cut := ⟨28892,[(66026219018932111,67205258644270184),(339563412097365133,341331971535372243),(0,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f28892 : AnnotatedLeaf := [⟨⟨31880849248240305,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12835488945846082,[0, 9, 6, 2, 7, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12302250860462399,[2, 7, 10, 11, 5, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨15039004983379148,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t28892 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done (.branch (0,0) (.branch (1,0) .done (.branch (2,1) .done (.branch (0,3) .done (.branch (2,0) .done .done)))) .done)) .done)
def c29020 : Cut := ⟨29020,[(66026219018932111,70742377520284405),(84890853024341283,85775132743344838),(0,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(6119317785085375,6799241983428195),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f29020 : AnnotatedLeaf := [⟨⟨33946804888796769,[0, 9, 8, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨606587455909928,[0, 9, 2, 1, 7]⟩,.terminal⟩,⟨⟨31291449041717897,[0, 9, 8, 2, 10, 1, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨6212752651503340,[0, 9, 8, 5, 11, 7]⟩,(.rotate 4 .terminal)⟩]
def t29020 : CornerProof.Search := (.branch (2,1) .done (.branch (0,0) (.branch (1,0) .done (.branch (0,1) .done (.branch (0,3) (.branch (2,0) .done .done) .done))) (.branch (2,3) .done .done)))
def c29479 : Cut := ⟨29479,[(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f29479 : AnnotatedLeaf := [⟨⟨8480480948946341,[9, 2, 7, 1, 4, 12]⟩,.terminal⟩,⟨⟨21598919543283505,[9, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11807999980486501,[9, 6, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨30170193565211587,[9, 6, 2, 7, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩]
def t29479 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) .done (.branch (2,1) (.branch (1,3) (.branch (0,3) .done (.branch (2,3) .done .done)) .done) (.branch (0,0) .done .done))))
def c29613 : Cut := ⟨29613,[(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,0),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]⟩
def f29613 : AnnotatedLeaf := [⟨⟨27267774031457460,[5, 0, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨34193260235092962,[0, 2, 7, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨2233029098668743,[4, 9, 7, 1, 8]⟩,.terminal⟩,⟨⟨8363530672708769,[0, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t29613 : CornerProof.Search := (.branch (0,1) .done (.branch (0,3) (.branch (2,0) (.branch (0,0) .done (.branch (2,1) (.branch (1,3) .done (.branch (2,3) .done .done)) .done)) .done) .done))
def c29775 : Cut := ⟨29775,[(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1614540466412324)]⟩
def f29775 : AnnotatedLeaf := [⟨⟨18512228718134527,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33601554329676528,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18917976167078033,[0, 6, 2, 7, 10, 11, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨1025834823038846,[0, 9, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t29775 : CornerProof.Search := (.branch (1,1) .done (.branch (2,0) (.branch (2,3) .done (.branch (2,1) (.branch (0,1) (.branch (0,3) (.branch (1,3) .done .done) .done) .done) .done)) .done))
def c29785 : Cut := ⟨29785,[(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-8610882487532389,-7534522176590841),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f29785 : AnnotatedLeaf := [⟨⟨15545630253729585,[0, 2, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3672135264332565,[0, 9, 2, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨19723776929768979,[0, 9, 6, 7, 10, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨33116051590096805,[7, 3, 5, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩]
def t29785 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (2,3) .done (.branch (0,0) (.branch (1,0) .done (.branch (1,1) .done (.branch (1,3) .done .done))) .done))) .done)
def c29881 : Cut := ⟨29881,[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f29881 : AnnotatedLeaf := [⟨⟨2560011688606083,[9, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11667086083332968,[0, 2, 1, 11, 8, 5, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1017624652831758,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨56812871613157125,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t29881 : CornerProof.Search := (.branch (1,3) (.branch (1,1) (.branch (2,1) (.branch (1,0) (.branch (2,0) .done (.branch (0,0) .done (.branch (0,3) .done .done))) .done) .done) .done) .done)
def cuts : List Cut := [c28645,c28892,c29020,c29479,c29613,c29775,c29785,c29881]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28645,t28645,c28645.box),(f28892,t28892,c28892.box),(f29020,t29020,c29020.box),(f29479,t29479,c29479.box),(f29613,t29613,c29613.box),(f29775,t29775,c29775.box),(f29785,t29785,c29785.box),(f29881,t29881,c29881.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28645 : FifthStrict.CornerKernel.rawCheck f28645 t28645 c28645.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28645 : StrictCut c28645 := physical c28645 f28645 t28645 check28645
theorem check28892 : FifthStrict.CornerKernel.rawCheck f28892 t28892 c28892.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28892 : StrictCut c28892 := physical c28892 f28892 t28892 check28892
theorem check29020 : FifthStrict.CornerKernel.rawCheck f29020 t29020 c29020.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29020 : StrictCut c29020 := physical c29020 f29020 t29020 check29020
theorem check29479 : FifthStrict.CornerKernel.rawCheck f29479 t29479 c29479.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29479 : StrictCut c29479 := physical c29479 f29479 t29479 check29479
theorem check29613 : FifthStrict.CornerKernel.rawCheck f29613 t29613 c29613.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29613 : StrictCut c29613 := physical c29613 f29613 t29613 check29613
theorem check29775 : FifthStrict.CornerKernel.rawCheck f29775 t29775 c29775.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29775 : StrictCut c29775 := physical c29775 f29775 t29775 check29775
theorem check29785 : FifthStrict.CornerKernel.rawCheck f29785 t29785 c29785.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29785 : StrictCut c29785 := physical c29785 f29785 t29785 check29785
theorem check29881 : FifthStrict.CornerKernel.rawCheck f29881 t29881 c29881.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29881 : StrictCut c29881 := physical c29881 f29881 t29881 check29881
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28645
  · exact area28892
  · exact area29020
  · exact area29479
  · exact area29613
  · exact area29775
  · exact area29785
  · exact area29881
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0993
