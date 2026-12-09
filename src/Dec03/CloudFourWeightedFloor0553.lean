import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0553
def c30409 : Cut := ⟨30409,[(70742377520284405,75458536021636699),(346637649849393573,360786125353450453),(14148475504056880,17685594380071100),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(0,8159090380113834),(-8610882487532389,-4931748557321294),(5439393586742556,6799241983428195),(-2152720621883098,0)]⟩
def f30409 : AnnotatedLeaf := [⟨⟨6545744412437878,[2, 7, 10, 1, 11, 8, 5, 0, 9]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨14801686467949370,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11057620286829195,[0, 2, 7, 10, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨39652542870711491,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t30409 : CornerProof.Search := .done
def c30419 : Cut := ⟨30419,[(71921417145622478,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-1076360310941549)]⟩
def f30419 : AnnotatedLeaf := [⟨⟨41831899252168433,[0, 9, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2873605326179223,[0, 9, 6, 2, 7, 11, 3, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27120115600247455,[0, 2, 7, 10, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨231973859332822,[0, 9, 2, 7, 11, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t30419 : CornerProof.Search := .done
def c30420 : Cut := ⟨30420,[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,10611356628042660),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f30420 : AnnotatedLeaf := [⟨⟨7301327589325446,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13533379354182371,[0, 9, 2, 7, 10, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3560569932635522,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨47662317161784595,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t30420 : CornerProof.Search := .done
def c30435 : Cut := ⟨30435,[(56593902016227524,58951981266903670),(28296951008113761,42445426512170641),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-16482796333807317,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f30435 : AnnotatedLeaf := [⟨⟨2421548263439449,[0, 9, 5, 1, 11, 7, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14563530268425371,[0, 2, 6, 10, 1, 7, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6285400751239008,[0, 9, 2, 1, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨48787114754824106,[0, 9, 5, 6, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t30435 : CornerProof.Search := .done
def c30450 : Cut := ⟨30450,[(61310060517579817,63668139768255964),(28296951008113761,42445426512170641),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f30450 : AnnotatedLeaf := [⟨⟨8669284591039376,[0, 5, 6, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨419288223784736,[0, 5, 10, 1, 11, 7, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24273015099014525,[0, 9, 2, 10, 1, 7, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38696006124089297,[0, 5, 6, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t30450 : CornerProof.Search := .done
def c30470 : Cut := ⟨30470,[(63668139768255964,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]⟩
def f30470 : AnnotatedLeaf := [⟨⟨25776811185898679,[4, 9, 5, 6, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20781681417379969,[4, 9, 2, 1, 11, 7]⟩,(.rotate 2 .terminal)⟩,⟨⟨14577101970537974,[4, 9, 2, 10, 1, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨10921999464111312,[5, 6, 10, 1, 11, 7, 4, 8]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t30470 : CornerProof.Search := .done
def c30494 : Cut := ⟨30494,[(16506554754733027,18864634005409174),(91965090776369723,113187804032455044),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(10763603109415485,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f30494 : AnnotatedLeaf := [⟨⟨1815703217526738,[9, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15699348469605933,[4, 12, 9, 5, 1]⟩,.terminal⟩,⟨⟨18996832592289389,[0, 5, 1, 11, 4]⟩,.terminal⟩,⟨⟨35545709758505874,[0, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t30494 : CornerProof.Search := .done
def c30496 : Cut := ⟨30496,[(56593902016227524,75458536021636699),(28296951008113761,30065510446120871),(0,1768559438007110),(-21757574346970227,-19037877553598949),(-6458161865649292,-2152720621883098),(-21757574346970227,-19037877553598949),(-10486721083748807,-8610882487532389),(-5439393586742557,-2719696793371279),(1076360310941548,1614540466412322)]⟩
def f30496 : AnnotatedLeaf := [⟨⟨2002248152573245,[4, 9, 2, 1, 7]⟩,.terminal⟩,⟨⟨1998052887390762,[4, 9, 5, 6, 1, 11, 7]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨39554687793316857,[5, 10, 1, 11, 7, 12, 8, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28502605204647070,[12, 9, 5, 1, 11, 7]⟩,(.rotate 1 .terminal)⟩]
def t30496 : CornerProof.Search := .done
def c30502 : Cut := ⟨30502,[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-7534522176590841,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]⟩
def f30502 : AnnotatedLeaf := [⟨⟨12600770916927539,[0, 5, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20227980560556583,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12131029190776544,[0, 5, 1, 11, 3, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨27097813369667268,[0, 8, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t30502 : CornerProof.Search := .done
def c30507 : Cut := ⟨30507,[(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-8610882487532389,-8072702332061615),(1359848396685639,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f30507 : AnnotatedLeaf := [⟨⟨8319709936078223,[0, 2, 10, 1, 11, 7, 4, 12]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨33355755461417776,[0, 9, 2, 10, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22478515137426635,[0, 9, 5, 10, 1, 11, 7, 4, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨7903613503005300,[0, 5, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t30507 : CornerProof.Search := .done
def c30508 : Cut := ⟨30508,[(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(3537118876014220,10611356628042660),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(1359848396685639,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f30508 : AnnotatedLeaf := [⟨⟨15723872206572180,[0, 9, 2, 3, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨24311490971927017,[0, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3856779246175054,[0, 9, 5, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨28165451613253684,[0, 9, 5, 10, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t30508 : CornerProof.Search := .done
def c30524 : Cut := ⟨30524,[(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-11787465139644762,-11301783264886261),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f30524 : AnnotatedLeaf := [⟨⟨22467152280886684,[5, 2, 10, 3, 1, 4, 0, 9, 8]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19539995333211936,[5, 2, 3, 1, 7, 12, 0, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22080837179788139,[5, 2, 10, 11, 7, 12, 0, 9, 8]⟩,(.cut 2 6 true (.side 11 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7969609244041174,[5, 2, 10, 3, 1, 7, 12, 0, 8]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t30524 : CornerProof.Search := .done
def c30526 : Cut := ⟨30526,[(61310060517579817,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,16318180760227669),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-11301783264886261,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-126546826073468)]⟩
def f30526 : AnnotatedLeaf := [⟨⟨22237141630471451,[0, 8, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨188698302371032,[0, 9, 5, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨379905289878495,[0, 9, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨49251848815206956,[0, 9, 5, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t30526 : CornerProof.Search := .done
def c30528 : Cut := ⟨30528,[(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(1359848396685639,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f30528 : AnnotatedLeaf := [⟨⟨3065740634544282,[0, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7228550500211049,[2, 10, 3, 7, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24779105197614042,[0, 8, 5, 3, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨36984197705558560,[0, 9, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t30528 : CornerProof.Search := .done
def c30530 : Cut := ⟨30530,[(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f30530 : AnnotatedLeaf := [⟨⟨5645115928050613,[0, 2, 5, 10, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9311537817809506,[0, 8, 5, 3, 7, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3810254828238901,[0, 8, 5, 10, 1, 7, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨53290685463828913,[0, 9, 5, 10, 1, 7, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t30530 : CornerProof.Search := .done
def c30535 : Cut := ⟨30535,[(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-13992684042240132,-12916323731298583),(2719696793371278,7725961910127046),(-4305441243766195,-2152720621883098)]⟩
def f30535 : AnnotatedLeaf := [⟨⟨16788780332035686,[5, 10, 11, 4, 0, 9, 2]⟩,(.rotate 3 .terminal)⟩,⟨⟨20617296283986056,[0, 2, 5, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16995798052711763,[0, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17655719369194429,[0, 9, 5, 1, 3, 7, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t30535 : CornerProof.Search := .done
def c30544 : Cut := ⟨30544,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(205152894808824767,212227132560853208),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-9149062643003164),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]⟩
def f30544 : AnnotatedLeaf := [⟨⟨24716221760276241,[11, 5, 9, 1, 4]⟩,.terminal⟩,⟨⟨34958703196687927,[0, 2, 9, 3, 7, 10]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4941360535962796,[11, 5, 9, 3, 7]⟩,.terminal⟩,⟨⟨7441308545000970,[11, 2, 9, 1, 7]⟩,.terminal⟩]
def t30544 : CornerProof.Search := .done
def c30552 : Cut := ⟨30552,[(58951981266903670,60131020892241743),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-4305441243766195),(0,339962099171409),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f30552 : AnnotatedLeaf := [⟨⟨22649051588972268,[0, 9, 2, 5, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3212907533785238,[0, 8, 2, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14072087619759849,[0, 9, 2, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32123547295410578,[0, 2, 5, 10, 1, 11, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩]
def t30552 : CornerProof.Search := .done
def cuts : List Cut := [c30409,c30419,c30420,c30435,c30450,c30470,c30494,c30496,c30502,c30507,c30508,c30524,c30526,c30528,c30530,c30535,c30544,c30552]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30409,t30409,c30409.box),(f30419,t30419,c30419.box),(f30420,t30420,c30420.box),(f30435,t30435,c30435.box),(f30450,t30450,c30450.box),(f30470,t30470,c30470.box),(f30494,t30494,c30494.box),(f30496,t30496,c30496.box),(f30502,t30502,c30502.box),(f30507,t30507,c30507.box),(f30508,t30508,c30508.box),(f30524,t30524,c30524.box),(f30526,t30526,c30526.box),(f30528,t30528,c30528.box),(f30530,t30530,c30530.box),(f30535,t30535,c30535.box),(f30544,t30544,c30544.box),(f30552,t30552,c30552.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30409 : FifthStrict.CornerKernel.rawCheck f30409 t30409 c30409.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30409 : StrictCut c30409 := physical c30409 f30409 t30409 check30409
theorem check30419 : FifthStrict.CornerKernel.rawCheck f30419 t30419 c30419.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30419 : StrictCut c30419 := physical c30419 f30419 t30419 check30419
theorem check30420 : FifthStrict.CornerKernel.rawCheck f30420 t30420 c30420.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30420 : StrictCut c30420 := physical c30420 f30420 t30420 check30420
theorem check30435 : FifthStrict.CornerKernel.rawCheck f30435 t30435 c30435.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30435 : StrictCut c30435 := physical c30435 f30435 t30435 check30435
theorem check30450 : FifthStrict.CornerKernel.rawCheck f30450 t30450 c30450.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30450 : StrictCut c30450 := physical c30450 f30450 t30450 check30450
theorem check30470 : FifthStrict.CornerKernel.rawCheck f30470 t30470 c30470.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30470 : StrictCut c30470 := physical c30470 f30470 t30470 check30470
theorem check30494 : FifthStrict.CornerKernel.rawCheck f30494 t30494 c30494.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30494 : StrictCut c30494 := physical c30494 f30494 t30494 check30494
theorem check30496 : FifthStrict.CornerKernel.rawCheck f30496 t30496 c30496.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30496 : StrictCut c30496 := physical c30496 f30496 t30496 check30496
theorem check30502 : FifthStrict.CornerKernel.rawCheck f30502 t30502 c30502.box = true := check_of_batch batchCheckOK 8 rfl
theorem area30502 : StrictCut c30502 := physical c30502 f30502 t30502 check30502
theorem check30507 : FifthStrict.CornerKernel.rawCheck f30507 t30507 c30507.box = true := check_of_batch batchCheckOK 9 rfl
theorem area30507 : StrictCut c30507 := physical c30507 f30507 t30507 check30507
theorem check30508 : FifthStrict.CornerKernel.rawCheck f30508 t30508 c30508.box = true := check_of_batch batchCheckOK 10 rfl
theorem area30508 : StrictCut c30508 := physical c30508 f30508 t30508 check30508
theorem check30524 : FifthStrict.CornerKernel.rawCheck f30524 t30524 c30524.box = true := check_of_batch batchCheckOK 11 rfl
theorem area30524 : StrictCut c30524 := physical c30524 f30524 t30524 check30524
theorem check30526 : FifthStrict.CornerKernel.rawCheck f30526 t30526 c30526.box = true := check_of_batch batchCheckOK 12 rfl
theorem area30526 : StrictCut c30526 := physical c30526 f30526 t30526 check30526
theorem check30528 : FifthStrict.CornerKernel.rawCheck f30528 t30528 c30528.box = true := check_of_batch batchCheckOK 13 rfl
theorem area30528 : StrictCut c30528 := physical c30528 f30528 t30528 check30528
theorem check30530 : FifthStrict.CornerKernel.rawCheck f30530 t30530 c30530.box = true := check_of_batch batchCheckOK 14 rfl
theorem area30530 : StrictCut c30530 := physical c30530 f30530 t30530 check30530
theorem check30535 : FifthStrict.CornerKernel.rawCheck f30535 t30535 c30535.box = true := check_of_batch batchCheckOK 15 rfl
theorem area30535 : StrictCut c30535 := physical c30535 f30535 t30535 check30535
theorem check30544 : FifthStrict.CornerKernel.rawCheck f30544 t30544 c30544.box = true := check_of_batch batchCheckOK 16 rfl
theorem area30544 : StrictCut c30544 := physical c30544 f30544 t30544 check30544
theorem check30552 : FifthStrict.CornerKernel.rawCheck f30552 t30552 c30552.box = true := check_of_batch batchCheckOK 17 rfl
theorem area30552 : StrictCut c30552 := physical c30552 f30552 t30552 check30552
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30409
  · exact area30419
  · exact area30420
  · exact area30435
  · exact area30450
  · exact area30470
  · exact area30494
  · exact area30496
  · exact area30502
  · exact area30507
  · exact area30508
  · exact area30524
  · exact area30526
  · exact area30528
  · exact area30530
  · exact area30535
  · exact area30544
  · exact area30552
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0553
