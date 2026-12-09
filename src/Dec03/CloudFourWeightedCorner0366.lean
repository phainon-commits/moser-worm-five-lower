import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0366
def c2615 : Cut := ⟨2615,[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f2615 : AnnotatedLeaf := [⟨⟨18684488179974205,[2, 7, 1, 4, 12, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14836877754389709,[2, 7, 10, 1, 5, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23069938217377893,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12994653663661789,[5, 0, 2, 7, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨2471636222524338,[5, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t2615 : CornerProof.Search := (.branch (1,0) (.branch (1,1) .done .done) .done)
def c2621 : Cut := ⟨2621,[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-3901806127163115,-3767261088295421),(-4079545190056918,-2719696793371279),(-4305441243766195,-4170896204898502),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f2621 : AnnotatedLeaf := [⟨⟨3782689047741815,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11888471427853391,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9369480112439458,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27363898474252187,[0, 9, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨19653054975641083,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t2621 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done .done) .done)
def c2640 : Cut := ⟨2640,[(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f2640 : AnnotatedLeaf := [⟨⟨9343757155348224,[0, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1457271093944520,[0, 9, 2, 7, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16165940950474790,[0, 2, 7, 10, 1, 11, 3, 8, 4, 5]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21704806160215493,[0, 6, 2, 7, 10, 1, 11, 3, 4, 5]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23385818677944907,[0, 9, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t2640 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done .done) .done)
def c2738 : Cut := ⟨2738,[(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,14148475504056880),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-915857064253646)]⟩
def f2738 : AnnotatedLeaf := [⟨⟨160436305022604,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨1255237522277944,[0, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6490985174106492,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨53573885589882140,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10577049446638754,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t2738 : CornerProof.Search := (.branch (1,0) .done (.branch (2,3) .done .done))
def c2764 : Cut := ⟨2764,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-4305441243766195,-1076360310941549)]⟩
def f2764 : AnnotatedLeaf := [⟨⟨10887764180607952,[0, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨22797138663689089,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5055859692601093,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨21549945289666331,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11766886211363469,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t2764 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done .done) .done)
def c2769 : Cut := ⟨2769,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,14148475504056880),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-12238635570170754,-11558711371827934),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-4305441243766195,-1076360310941549)]⟩
def f2769 : AnnotatedLeaf := [⟨⟨2471225779997062,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨39007579341656813,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7815206177091741,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15640568079429594,[0, 9, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7123014659752724,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal)))⟩]
def t2769 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done .done) .done)
def c2929 : Cut := ⟨2929,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f2929 : AnnotatedLeaf := [⟨⟨2057365654771202,[0, 6, 2, 1, 11, 5]⟩,(.rotate 2 .terminal)⟩,⟨⟨34887354649375333,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9082335293311408,[0, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6192679711647383,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19837858728822608,[0, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2929 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c3223 : Cut := ⟨3223,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f3223 : AnnotatedLeaf := [⟨⟨2616185915420606,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2805265906867258,[0, 8, 5, 3, 1, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨32176623189796659,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 8 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20443192670826654,[0, 9, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14016326355016757,[0, 9, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t3223 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done .done) .done)
def cuts : List Cut := [c2615,c2621,c2640,c2738,c2764,c2769,c2929,c3223]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2615,t2615,c2615.box),(f2621,t2621,c2621.box),(f2640,t2640,c2640.box),(f2738,t2738,c2738.box),(f2764,t2764,c2764.box),(f2769,t2769,c2769.box),(f2929,t2929,c2929.box),(f3223,t3223,c3223.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2615 : FifthStrict.CornerKernel.rawCheck f2615 t2615 c2615.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2615 : StrictCut c2615 := physical c2615 f2615 t2615 check2615
theorem check2621 : FifthStrict.CornerKernel.rawCheck f2621 t2621 c2621.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2621 : StrictCut c2621 := physical c2621 f2621 t2621 check2621
theorem check2640 : FifthStrict.CornerKernel.rawCheck f2640 t2640 c2640.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2640 : StrictCut c2640 := physical c2640 f2640 t2640 check2640
theorem check2738 : FifthStrict.CornerKernel.rawCheck f2738 t2738 c2738.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2738 : StrictCut c2738 := physical c2738 f2738 t2738 check2738
theorem check2764 : FifthStrict.CornerKernel.rawCheck f2764 t2764 c2764.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2764 : StrictCut c2764 := physical c2764 f2764 t2764 check2764
theorem check2769 : FifthStrict.CornerKernel.rawCheck f2769 t2769 c2769.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2769 : StrictCut c2769 := physical c2769 f2769 t2769 check2769
theorem check2929 : FifthStrict.CornerKernel.rawCheck f2929 t2929 c2929.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2929 : StrictCut c2929 := physical c2929 f2929 t2929 check2929
theorem check3223 : FifthStrict.CornerKernel.rawCheck f3223 t3223 c3223.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3223 : StrictCut c3223 := physical c3223 f3223 t3223 check3223
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2615
  · exact area2621
  · exact area2640
  · exact area2738
  · exact area2764
  · exact area2769
  · exact area2929
  · exact area3223
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0366
