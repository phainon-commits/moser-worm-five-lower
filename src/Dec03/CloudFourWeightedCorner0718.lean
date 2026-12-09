import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0718
def c28479 : Cut := ⟨28479,[(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,14148475504056880),(-16998104958570491,-16318180760227671),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f28479 : AnnotatedLeaf := [⟨⟨54209677753999150,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1276869645608931,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9671173594715508,[0, 9, 6, 2, 7, 1, 12, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6899873043604344,[0, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t28479 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) (.branch (1,0) .done .done) .done)) .done)
def c28600 : Cut := ⟨28600,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,10611356628042660),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f28600 : AnnotatedLeaf := [⟨⟨20461043591116307,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1233796715603398,[0, 9, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨22623769988555049,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨27738983742653180,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t28600 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) (.branch (0,0) (.branch (0,3) .done .done) .done) .done))
def c28776 : Cut := ⟨28776,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,14148475504056880),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f28776 : AnnotatedLeaf := [⟨⟨270960692605651,[0, 6, 2, 1, 3, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3913538216451657,[2, 7, 1, 3, 5, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨159395361020173,[0, 6, 2, 7, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨67713699767850454,[0, 6, 2, 7, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t28776 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (1,3) (.branch (0,1) .done .done) .done) .done) .done)
def c28808 : Cut := ⟨28808,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f28808 : AnnotatedLeaf := [⟨⟨6052297899576226,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨33617117184721652,[0, 9, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5724836342811317,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨26663342610818740,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t28808 : CornerProof.Search := (.branch (0,1) (.branch (1,0) .done (.branch (0,0) (.branch (1,1) .done .done) .done)) .done)
def c29073 : Cut := ⟨29073,[(61310060517579817,63668139768255964),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f29073 : AnnotatedLeaf := [⟨⟨31516284659844514,[0, 9, 8, 5, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨448501381214029,[0, 9, 5, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨21918892492989103,[0, 9, 2, 10, 1, 11, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨18173915503880288,[0, 9, 2, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t29073 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (0,3) .done (.branch (1,1) .done .done))) .done)
def c29089 : Cut := ⟨29089,[(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(4759469388399736,5439393586742556),(-11628864934015402,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f29089 : AnnotatedLeaf := [⟨⟨3083834299491040,[0, 9, 8, 2, 10, 3, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨36267090798138546,[0, 9, 8, 5, 10, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25069961233447269,[0, 9, 2, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7636707706851079,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t29089 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done (.branch (2,0) (.branch (1,3) .done .done) .done)) .done)
def c29193 : Cut := ⟨29193,[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f29193 : AnnotatedLeaf := [⟨⟨14131020139216551,[4, 12, 0, 2, 1, 11, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨32132788681845943,[4, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11808151001395605,[9, 10, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨13985634215469836,[4, 12, 0, 2, 8, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t29193 : CornerProof.Search := (.branch (0,3) (.branch (1,0) (.branch (0,0) .done (.branch (2,0) .done .done)) .done) .done)
def c29264 : Cut := ⟨29264,[(56593902016227524,58951981266903670),(148558992792597245,162707468296654125),(0,14148475504056880),(-10878787173485114,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f29264 : AnnotatedLeaf := [⟨⟨12181675303091666,[0, 8, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15802764823692575,[0, 9, 2, 10, 1, 6, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18121842290915245,[0, 8, 5, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨25951311620228448,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t29264 : CornerProof.Search := (.branch (1,0) (.branch (2,0) (.branch (0,0) .done .done) .done) (.branch (2,0) .done .done))
def cuts : List Cut := [c28479,c28600,c28776,c28808,c29073,c29089,c29193,c29264]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28479,t28479,c28479.box),(f28600,t28600,c28600.box),(f28776,t28776,c28776.box),(f28808,t28808,c28808.box),(f29073,t29073,c29073.box),(f29089,t29089,c29089.box),(f29193,t29193,c29193.box),(f29264,t29264,c29264.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28479 : FifthStrict.CornerKernel.rawCheck f28479 t28479 c28479.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28479 : StrictCut c28479 := physical c28479 f28479 t28479 check28479
theorem check28600 : FifthStrict.CornerKernel.rawCheck f28600 t28600 c28600.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28600 : StrictCut c28600 := physical c28600 f28600 t28600 check28600
theorem check28776 : FifthStrict.CornerKernel.rawCheck f28776 t28776 c28776.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28776 : StrictCut c28776 := physical c28776 f28776 t28776 check28776
theorem check28808 : FifthStrict.CornerKernel.rawCheck f28808 t28808 c28808.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28808 : StrictCut c28808 := physical c28808 f28808 t28808 check28808
theorem check29073 : FifthStrict.CornerKernel.rawCheck f29073 t29073 c29073.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29073 : StrictCut c29073 := physical c29073 f29073 t29073 check29073
theorem check29089 : FifthStrict.CornerKernel.rawCheck f29089 t29089 c29089.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29089 : StrictCut c29089 := physical c29089 f29089 t29089 check29089
theorem check29193 : FifthStrict.CornerKernel.rawCheck f29193 t29193 c29193.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29193 : StrictCut c29193 := physical c29193 f29193 t29193 check29193
theorem check29264 : FifthStrict.CornerKernel.rawCheck f29264 t29264 c29264.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29264 : StrictCut c29264 := physical c29264 f29264 t29264 check29264
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28479
  · exact area28600
  · exact area28776
  · exact area28808
  · exact area29073
  · exact area29089
  · exact area29193
  · exact area29264
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0718
