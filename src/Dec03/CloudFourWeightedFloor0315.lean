import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0315
def c20544 : Cut := ⟨20544,[(63668139768255964,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,8842797190035550),(8159090380113834,9518938776799473),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-12868090539577415,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f20544 : AnnotatedLeaf := [⟨⟨27601662693264988,[0, 9, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24376221677745574,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20079709666917372,[0, 6, 2, 10, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩]
def t20544 : CornerProof.Search := .done
def c20562 : Cut := ⟨20562,[(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,-6799241983428197),(-6458161865649292,-2235887335193852),(-2719696793371279,0),(0,4305441243766194)]⟩
def f20562 : AnnotatedLeaf := [⟨⟨32132649682747044,[0, 2, 1, 9, 8, 5, 10]⟩,(.rotate 1 .terminal)⟩,⟨⟨38120104034312449,[0, 6, 2, 7, 12, 1, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1804840320868442,[0, 6, 2, 7, 1, 9, 10, 11]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩]
def t20562 : CornerProof.Search := .done
def c20568 : Cut := ⟨20568,[(63668139768255964,64847179393594037),(311266461089251372,321877817717294032),(7958517471031995,8842797190035550),(17678029156913308,19037877553598947),(-6458161865649292,-5919981710178518),(8159090380113834,10878787173485113),(-11593235336067408,-8799775705695293),(4079545190056917,4759469388399736),(-1614540466412324,-1076360310941549)]⟩
def f20568 : AnnotatedLeaf := [⟨⟨3464061467558269,[2, 10, 3, 11, 4, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨70974208111567,[0, 2, 10, 1, 3, 11, 5]⟩,.terminal⟩,⟨⟨68522558362258099,[0, 9, 2, 10, 1, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t20568 : CornerProof.Search := .done
def c20609 : Cut := ⟨20609,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,-859447497336995)]⟩
def f20609 : AnnotatedLeaf := [⟨⟨52745630869771733,[4, 9, 6, 2, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17956913410916722,[4, 9, 6, 2, 10, 1, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1355049757239480,[4, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t20609 : CornerProof.Search := .done
def c20643 : Cut := ⟨20643,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f20643 : AnnotatedLeaf := [⟨⟨1381087265823014,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨61939310916366551,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨8737195855738369,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t20643 : CornerProof.Search := .done
def c20676 : Cut := ⟨20676,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f20676 : AnnotatedLeaf := [⟨⟨4248400380268176,[6, 2, 7, 10, 1, 12, 0]⟩,.terminal⟩,⟨⟨5055190277552480,[0, 6, 2, 7, 10, 1, 3, 12]⟩,.terminal⟩,⟨⟨62754003380107278,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t20676 : CornerProof.Search := .done
def c20680 : Cut := ⟨20680,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f20680 : AnnotatedLeaf := [⟨⟨17926589773905711,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12530250959888786,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨41600753304133437,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20680 : CornerProof.Search := .done
def c20681 : Cut := ⟨20681,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7803612254326228),(-13598483966856393,-13258521867684984),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f20681 : AnnotatedLeaf := [⟨⟨17926589773905711,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨12530250959888786,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨41600753304133437,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.rotate 2 .terminal)⟩]
def t20681 : CornerProof.Search := .done
def c20682 : Cut := ⟨20682,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-7803612254326228,-7534522176590841),(-13598483966856393,-13258521867684984),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f20682 : AnnotatedLeaf := [⟨⟨17926589773905711,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨12530250959888786,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨41600753304133437,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.rotate 2 .terminal)⟩]
def t20682 : CornerProof.Search := .done
def c20687 : Cut := ⟨20687,[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,15032755223060435),(-21757574346970227,-19037877553598949),(-6458161865649292,-5381801554707744),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-4305441243766195)]⟩
def f20687 : AnnotatedLeaf := [⟨⟨1457656888845728,[4, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11591423736095699,[4, 0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 3 8 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨59008513412986508,[4, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t20687 : CornerProof.Search := .done
def c20688 : Cut := ⟨20688,[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-8610882487532389,-4305441243766195)]⟩
def f20688 : AnnotatedLeaf := [⟨⟨24239455715743241,[4, 0, 9, 2, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8127373293349318,[4, 0, 9, 6, 2, 7, 1, 11, 3]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨39690765028835376,[4, 9, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t20688 : CornerProof.Search := .done
def c20695 : Cut := ⟨20695,[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-8610882487532389,-4305441243766195)]⟩
def f20695 : AnnotatedLeaf := [⟨⟨4752106813656919,[4, 0, 9, 2, 1, 11, 8]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨39473174225328520,[4, 9, 2, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27832312998942496,[4, 0, 9, 6, 2, 7, 1, 11, 3]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 5 true (.side 9 true) .terminal .terminal) .terminal)⟩]
def t20695 : CornerProof.Search := .done
def c20722 : Cut := ⟨20722,[(70152857707615368,70742377520284405),(344869090411386463,345311230270888240),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8072702332061615,-7534522176590841),(-9518938776799475,-8159090380113836),(-9418152720738551,-9149062643003164),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f20722 : AnnotatedLeaf := [⟨⟨22047885314092189,[6, 2, 10, 1, 11, 4, 0, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9576541509387002,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨40433167214448744,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20722 : CornerProof.Search := .done
def c20760 : Cut := ⟨20760,[(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f20760 : AnnotatedLeaf := [⟨⟨52146444357376696,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨2878751757355363,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨17032397923195876,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t20760 : CornerProof.Search := .done
def c20762 : Cut := ⟨20762,[(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f20762 : AnnotatedLeaf := [⟨⟨52146444357376696,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨2878751757355363,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨17032397923195876,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t20762 : CornerProof.Search := .done
def c20767 : Cut := ⟨20767,[(70152857707615368,70742377520284405),(343984810692382908,344869090411386463),(0,1768559438007110),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f20767 : AnnotatedLeaf := [⟨⟨52146444357376696,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨2878751757355363,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨17032397923195876,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t20767 : CornerProof.Search := .done
def c20774 : Cut := ⟨20774,[(70742377520284405,71921417145622478),(342658391113877575,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f20774 : AnnotatedLeaf := [⟨⟨13421061452973196,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨23057206554190175,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨35579326030764564,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t20774 : CornerProof.Search := .done
def c20775 : Cut := ⟨20775,[(70742377520284405,71921417145622478),(342658391113877575,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f20775 : AnnotatedLeaf := [⟨⟨23015128305978945,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨45466223777013376,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3576241954935613,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t20775 : CornerProof.Search := .done
def cuts : List Cut := [c20544,c20562,c20568,c20609,c20643,c20676,c20680,c20681,c20682,c20687,c20688,c20695,c20722,c20760,c20762,c20767,c20774,c20775]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20544,t20544,c20544.box),(f20562,t20562,c20562.box),(f20568,t20568,c20568.box),(f20609,t20609,c20609.box),(f20643,t20643,c20643.box),(f20676,t20676,c20676.box),(f20680,t20680,c20680.box),(f20681,t20681,c20681.box),(f20682,t20682,c20682.box),(f20687,t20687,c20687.box),(f20688,t20688,c20688.box),(f20695,t20695,c20695.box),(f20722,t20722,c20722.box),(f20760,t20760,c20760.box),(f20762,t20762,c20762.box),(f20767,t20767,c20767.box),(f20774,t20774,c20774.box),(f20775,t20775,c20775.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20544 : FifthStrict.CornerKernel.rawCheck f20544 t20544 c20544.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20544 : StrictCut c20544 := physical c20544 f20544 t20544 check20544
theorem check20562 : FifthStrict.CornerKernel.rawCheck f20562 t20562 c20562.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20562 : StrictCut c20562 := physical c20562 f20562 t20562 check20562
theorem check20568 : FifthStrict.CornerKernel.rawCheck f20568 t20568 c20568.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20568 : StrictCut c20568 := physical c20568 f20568 t20568 check20568
theorem check20609 : FifthStrict.CornerKernel.rawCheck f20609 t20609 c20609.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20609 : StrictCut c20609 := physical c20609 f20609 t20609 check20609
theorem check20643 : FifthStrict.CornerKernel.rawCheck f20643 t20643 c20643.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20643 : StrictCut c20643 := physical c20643 f20643 t20643 check20643
theorem check20676 : FifthStrict.CornerKernel.rawCheck f20676 t20676 c20676.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20676 : StrictCut c20676 := physical c20676 f20676 t20676 check20676
theorem check20680 : FifthStrict.CornerKernel.rawCheck f20680 t20680 c20680.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20680 : StrictCut c20680 := physical c20680 f20680 t20680 check20680
theorem check20681 : FifthStrict.CornerKernel.rawCheck f20681 t20681 c20681.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20681 : StrictCut c20681 := physical c20681 f20681 t20681 check20681
theorem check20682 : FifthStrict.CornerKernel.rawCheck f20682 t20682 c20682.box = true := check_of_batch batchCheckOK 8 rfl
theorem area20682 : StrictCut c20682 := physical c20682 f20682 t20682 check20682
theorem check20687 : FifthStrict.CornerKernel.rawCheck f20687 t20687 c20687.box = true := check_of_batch batchCheckOK 9 rfl
theorem area20687 : StrictCut c20687 := physical c20687 f20687 t20687 check20687
theorem check20688 : FifthStrict.CornerKernel.rawCheck f20688 t20688 c20688.box = true := check_of_batch batchCheckOK 10 rfl
theorem area20688 : StrictCut c20688 := physical c20688 f20688 t20688 check20688
theorem check20695 : FifthStrict.CornerKernel.rawCheck f20695 t20695 c20695.box = true := check_of_batch batchCheckOK 11 rfl
theorem area20695 : StrictCut c20695 := physical c20695 f20695 t20695 check20695
theorem check20722 : FifthStrict.CornerKernel.rawCheck f20722 t20722 c20722.box = true := check_of_batch batchCheckOK 12 rfl
theorem area20722 : StrictCut c20722 := physical c20722 f20722 t20722 check20722
theorem check20760 : FifthStrict.CornerKernel.rawCheck f20760 t20760 c20760.box = true := check_of_batch batchCheckOK 13 rfl
theorem area20760 : StrictCut c20760 := physical c20760 f20760 t20760 check20760
theorem check20762 : FifthStrict.CornerKernel.rawCheck f20762 t20762 c20762.box = true := check_of_batch batchCheckOK 14 rfl
theorem area20762 : StrictCut c20762 := physical c20762 f20762 t20762 check20762
theorem check20767 : FifthStrict.CornerKernel.rawCheck f20767 t20767 c20767.box = true := check_of_batch batchCheckOK 15 rfl
theorem area20767 : StrictCut c20767 := physical c20767 f20767 t20767 check20767
theorem check20774 : FifthStrict.CornerKernel.rawCheck f20774 t20774 c20774.box = true := check_of_batch batchCheckOK 16 rfl
theorem area20774 : StrictCut c20774 := physical c20774 f20774 t20774 check20774
theorem check20775 : FifthStrict.CornerKernel.rawCheck f20775 t20775 c20775.box = true := check_of_batch batchCheckOK 17 rfl
theorem area20775 : StrictCut c20775 := physical c20775 f20775 t20775 check20775
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20544
  · exact area20562
  · exact area20568
  · exact area20609
  · exact area20643
  · exact area20676
  · exact area20680
  · exact area20681
  · exact area20682
  · exact area20687
  · exact area20688
  · exact area20695
  · exact area20722
  · exact area20760
  · exact area20762
  · exact area20767
  · exact area20774
  · exact area20775
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0315
