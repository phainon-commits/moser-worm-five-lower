import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0320
def c11536 : Cut := ⟨11536,[(70742377520284405,75458536021636699),(343100530973379353,343984810692382908),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f11536 : AnnotatedLeaf := [⟨⟨3555966533240409,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨4659268818304769,[12, 0, 6, 2, 1, 3, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨9689907848589429,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨54152450837793327,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t11536 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def c11618 : Cut := ⟨11618,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,10611356628042660),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-1076360310941549)]⟩
def f11618 : AnnotatedLeaf := [⟨⟨32098051549298160,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16258628561720870,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6139000341050235,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17561913585858669,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t11618 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done .done) .done)
def c11731 : Cut := ⟨11731,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,14148475504056880),(-16318180760227671,-14958332363542032),(6458161865649291,7534522176590839),(-16318180760227671,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,6458161865649291)]⟩
def f11731 : AnnotatedLeaf := [⟨⟨12606840183958166,[0, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 3 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨8188013361611936,[0, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨50073667908994939,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1189072583362893,[9, 5, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def t11731 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c11769 : Cut := ⟨11769,[(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(0,10611356628042660),(10878787173485113,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f11769 : AnnotatedLeaf := [⟨⟨7245043979083173,[0, 9, 6, 2, 7, 10, 11, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨27455762926815189,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8167282535922412,[0, 9, 6, 2, 7, 10, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨29189504596107160,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def t11769 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done .done))
def c11835 : Cut := ⟨11835,[(61310060517579817,62489100142917890),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]⟩
def f11835 : AnnotatedLeaf := [⟨⟨1647972019511783,[0, 7, 8, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨48042717991737289,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20968119489198814,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1398784537480048,[0, 9, 7, 8, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t11835 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done .done))
def c11836 : Cut := ⟨11836,[(61310060517579817,62489100142917890),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]⟩
def f11836 : AnnotatedLeaf := [⟨⟨1647972019511783,[0, 7, 8, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨48042717991737289,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20968119489198814,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1398784537480048,[0, 9, 7, 8, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t11836 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done .done))
def c11875 : Cut := ⟨11875,[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f11875 : AnnotatedLeaf := [⟨⟨3779554185895884,[4, 9, 10, 1]⟩,.terminal⟩,⟨⟨23688363848227186,[4, 9, 7, 1, 11]⟩,.terminal⟩,⟨⟨8999152871445152,[9, 10, 1, 11, 5, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨35590523132359711,[9, 0, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t11875 : CornerProof.Search := (.branch (0,1) (.branch (2,3) .done .done) .done)
def c11907 : Cut := ⟨11907,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-2719696793371279,0),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f11907 : AnnotatedLeaf := [⟨⟨37466777645008917,[0, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13178379762876769,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6761135657886727,[9, 2, 7, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨14651300972155521,[0, 6, 2, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t11907 : CornerProof.Search := (.branch (2,1) (.branch (2,0) .done .done) .done)
def cuts : List Cut := [c11536,c11618,c11731,c11769,c11835,c11836,c11875,c11907]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11536,t11536,c11536.box),(f11618,t11618,c11618.box),(f11731,t11731,c11731.box),(f11769,t11769,c11769.box),(f11835,t11835,c11835.box),(f11836,t11836,c11836.box),(f11875,t11875,c11875.box),(f11907,t11907,c11907.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11536 : FifthStrict.CornerKernel.rawCheck f11536 t11536 c11536.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11536 : StrictCut c11536 := physical c11536 f11536 t11536 check11536
theorem check11618 : FifthStrict.CornerKernel.rawCheck f11618 t11618 c11618.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11618 : StrictCut c11618 := physical c11618 f11618 t11618 check11618
theorem check11731 : FifthStrict.CornerKernel.rawCheck f11731 t11731 c11731.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11731 : StrictCut c11731 := physical c11731 f11731 t11731 check11731
theorem check11769 : FifthStrict.CornerKernel.rawCheck f11769 t11769 c11769.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11769 : StrictCut c11769 := physical c11769 f11769 t11769 check11769
theorem check11835 : FifthStrict.CornerKernel.rawCheck f11835 t11835 c11835.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11835 : StrictCut c11835 := physical c11835 f11835 t11835 check11835
theorem check11836 : FifthStrict.CornerKernel.rawCheck f11836 t11836 c11836.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11836 : StrictCut c11836 := physical c11836 f11836 t11836 check11836
theorem check11875 : FifthStrict.CornerKernel.rawCheck f11875 t11875 c11875.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11875 : StrictCut c11875 := physical c11875 f11875 t11875 check11875
theorem check11907 : FifthStrict.CornerKernel.rawCheck f11907 t11907 c11907.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11907 : StrictCut c11907 := physical c11907 f11907 t11907 check11907
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11536
  · exact area11618
  · exact area11731
  · exact area11769
  · exact area11835
  · exact area11836
  · exact area11875
  · exact area11907
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0320
