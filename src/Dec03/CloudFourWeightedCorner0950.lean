import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0950
def c10173 : Cut := ⟨10173,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-2719696793371279,0),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f10173 : AnnotatedLeaf := [⟨⟨20081116447325775,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2229382984410424,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8604737127682457,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8761904972457531,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32380452506051746,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t10173 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done (.branch (1,3) .done (.branch (2,1) (.branch (0,3) .done (.branch (1,1) .done .done)) .done))) .done)
def c10221 : Cut := ⟨10221,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f10221 : AnnotatedLeaf := [⟨⟨26582436272175360,[0, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15865243225294289,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2165728746989199,[0, 9, 7, 10, 1, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3441330323058252,[0, 6, 7, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24002855470410833,[0, 9, 6, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t10221 : CornerProof.Search := (.branch (0,1) .done (.branch (2,3) .done (.branch (1,1) (.branch (2,1) (.branch (0,0) .done (.branch (1,0) .done .done)) .done) .done)))
def c10246 : Cut := ⟨10246,[(66026219018932111,67205258644270184),(336026293221350912,337794852659358022),(0,7074237752028440),(10878787173485113,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]⟩
def f10246 : AnnotatedLeaf := [⟨⟨11373901087698902,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨1675662814476174,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨16294521569679517,[0, 6, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨31815816805459694,[2, 7, 1, 3, 5, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10897691760613648,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t10246 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) .done (.branch (0,3) (.branch (1,1) (.branch (0,0) .done (.branch (1,0) .done .done)) .done) .done)))
def c10511 : Cut := ⟨10511,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f10511 : AnnotatedLeaf := [⟨⟨11154940840991256,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1748313588303885,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨21492466027766187,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3844893634268874,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨33816979946597733,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t10511 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,1) .done (.branch (0,3) .done (.branch (1,3) (.branch (2,0) .done .done) .done))) .done))
def c10534 : Cut := ⟨10534,[(74279496396298625,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,14148475504056880),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f10534 : AnnotatedLeaf := [⟨⟨7167883698581043,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨4697755427798773,[0, 9, 6, 2, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17242153887470590,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17528442239405386,[0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨25421358784672142,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t10534 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done (.branch (0,1) (.branch (0,0) (.branch (1,3) .done (.branch (1,1) .done .done)) .done) .done)) .done)
def c10642 : Cut := ⟨10642,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,14148475504056880),(-11558711371827934,-10878787173485114),(6996342021120065,7534522176590839),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-1359848396685640),(0,4305441243766194)]⟩
def f10642 : AnnotatedLeaf := [⟨⟨20104388095838670,[0, 2, 5, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4282745479544850,[0, 2, 8, 5, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨27632403687860667,[0, 2, 8, 5, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1964258524305320,[0, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18073798250378427,[0, 2, 8, 5, 3, 10, 1, 6, 4, 7]⟩,(.cut 3 8 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t10642 : CornerProof.Search := (.branch (2,0) (.branch (0,1) .done (.branch (0,3) (.branch (1,0) .done .done) (.branch (0,0) .done (.branch (1,3) .done .done)))) .done)
def c10798 : Cut := ⟨10798,[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f10798 : AnnotatedLeaf := [⟨⟨25857290006836631,[0, 9, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1233023536385575,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3302833033243969,[0, 2, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨29437930069081944,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12226517392379814,[0, 9, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t10798 : CornerProof.Search := (.branch (1,0) (.branch (0,3) (.branch (2,0) .done (.branch (0,1) (.branch (1,3) .done (.branch (0,0) .done .done)) .done)) .done) .done)
def c11222 : Cut := ⟨11222,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f11222 : AnnotatedLeaf := [⟨⟨41368835721549584,[2, 7, 10, 1, 11, 8, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4237256961580586,[0, 9, 2, 7, 10, 1, 8, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨10481698741501957,[0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨9044731173171587,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6925071440124219,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11222 : CornerProof.Search := (.branch (2,0) (.branch (1,3) (.branch (1,1) (.branch (0,0) .done (.branch (2,1) (.branch (0,3) .done .done) .done)) .done) .done) .done)
def cuts : List Cut := [c10173,c10221,c10246,c10511,c10534,c10642,c10798,c11222]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10173,t10173,c10173.box),(f10221,t10221,c10221.box),(f10246,t10246,c10246.box),(f10511,t10511,c10511.box),(f10534,t10534,c10534.box),(f10642,t10642,c10642.box),(f10798,t10798,c10798.box),(f11222,t11222,c11222.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10173 : FifthStrict.CornerKernel.rawCheck f10173 t10173 c10173.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10173 : StrictCut c10173 := physical c10173 f10173 t10173 check10173
theorem check10221 : FifthStrict.CornerKernel.rawCheck f10221 t10221 c10221.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10221 : StrictCut c10221 := physical c10221 f10221 t10221 check10221
theorem check10246 : FifthStrict.CornerKernel.rawCheck f10246 t10246 c10246.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10246 : StrictCut c10246 := physical c10246 f10246 t10246 check10246
theorem check10511 : FifthStrict.CornerKernel.rawCheck f10511 t10511 c10511.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10511 : StrictCut c10511 := physical c10511 f10511 t10511 check10511
theorem check10534 : FifthStrict.CornerKernel.rawCheck f10534 t10534 c10534.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10534 : StrictCut c10534 := physical c10534 f10534 t10534 check10534
theorem check10642 : FifthStrict.CornerKernel.rawCheck f10642 t10642 c10642.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10642 : StrictCut c10642 := physical c10642 f10642 t10642 check10642
theorem check10798 : FifthStrict.CornerKernel.rawCheck f10798 t10798 c10798.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10798 : StrictCut c10798 := physical c10798 f10798 t10798 check10798
theorem check11222 : FifthStrict.CornerKernel.rawCheck f11222 t11222 c11222.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11222 : StrictCut c11222 := physical c11222 f11222 t11222 check11222
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10173
  · exact area10221
  · exact area10246
  · exact area10511
  · exact area10534
  · exact area10642
  · exact area10798
  · exact area11222
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0950
