import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0435
def c6468 : Cut := ⟨6468,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6468 : AnnotatedLeaf := [⟨⟨104322967035479,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12356233167323883,[2, 7, 1, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17659657749054166,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨41937380154514407,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t6468 : CornerProof.Search := .done
def c6471 : Cut := ⟨6471,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f6471 : AnnotatedLeaf := [⟨⟨22115837498767400,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5160976734322870,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨43640536545671415,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨1140243259166249,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t6471 : CornerProof.Search := .done
def c6475 : Cut := ⟨6475,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6475 : AnnotatedLeaf := [⟨⟨104322967035479,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12356233167323883,[2, 7, 1, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨17659657749054166,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨41937380154514407,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.rotate 4 .terminal)⟩]
def t6475 : CornerProof.Search := .done
def c6476 : Cut := ⟨6476,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6476 : AnnotatedLeaf := [⟨⟨11239302413326348,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨51699665965204857,[2, 7, 10, 1, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1443524665272633,[0, 6, 2, 7, 10, 1, 5, 4]⟩,.terminal⟩,⟨⟨7675100994124096,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t6476 : CornerProof.Search := .done
def c6489 : Cut := ⟨6489,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6489 : AnnotatedLeaf := [⟨⟨8883305589279999,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8670847448196465,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33853157398433197,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20650283602018273,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6489 : CornerProof.Search := .done
def c6491 : Cut := ⟨6491,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6491 : AnnotatedLeaf := [⟨⟨8343253313801779,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9078325873742275,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨43958733989759978,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10677280860623902,[0, 9, 6, 2, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t6491 : CornerProof.Search := .done
def c6492 : Cut := ⟨6492,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6492 : AnnotatedLeaf := [⟨⟨8883305589279999,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8670847448196465,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33853157398433197,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20650283602018273,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6492 : CornerProof.Search := .done
def c6530 : Cut := ⟨6530,[(71331897332953441,71921417145622478),(344426950551884685,344869090411386463),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-9956332876209325,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-980061821693321)]⟩
def f6530 : AnnotatedLeaf := [⟨⟨26572444982358843,[2, 7, 1, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16544370484661448,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨25615267499610463,[0, 6, 2, 7, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨3325511071297180,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t6530 : CornerProof.Search := .done
def c6532 : Cut := ⟨6532,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6532 : AnnotatedLeaf := [⟨⟨17566529505713231,[9, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨37793971435754381,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨9962691094192042,[0, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6734402002268279,[9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 12 true) .terminal .terminal))⟩]
def t6532 : CornerProof.Search := .done
def c6533 : Cut := ⟨6533,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6533 : AnnotatedLeaf := [⟨⟨17566529505713231,[9, 6, 2, 7, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨37793971435754381,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨9962691094192042,[0, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6734402002268279,[9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t6533 : CornerProof.Search := .done
def c6542 : Cut := ⟨6542,[(0,2358079250676146),(122030601222490594,123799160660497704),(0,3537118876014220),(-12238635570170754,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f6542 : AnnotatedLeaf := [⟨⟨18986008498783823,[7, 0, 2, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12536487989534821,[0, 2, 5, 10, 1, 11, 4, 7, 12, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2825835830775131,[7, 0, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨37709261718834160,[0, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t6542 : CornerProof.Search := .done
def c6543 : Cut := ⟨6543,[(0,2358079250676146),(122030601222490594,123799160660497704),(0,3537118876014220),(-12238635570170754,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,6458161865649291)]⟩
def f6543 : AnnotatedLeaf := [⟨⟨18986008498783823,[7, 0, 2, 5, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨12536487989534821,[0, 2, 5, 10, 1, 11, 4, 7, 12, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2825835830775131,[7, 0, 2, 3, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨37709261718834160,[0, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t6543 : CornerProof.Search := .done
def c6558 : Cut := ⟨6558,[(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6558 : AnnotatedLeaf := [⟨⟨14146848468584958,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,.terminal⟩,⟨⟨17773071880214512,[7, 0, 9, 5, 10, 1, 6, 4]⟩,.terminal⟩,⟨⟨8825783966340344,[0, 9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨31311889722788119,[7, 0, 9, 8, 5, 1, 11, 6, 4]⟩,.terminal⟩]
def t6558 : CornerProof.Search := .done
def c6562 : Cut := ⟨6562,[(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f6562 : AnnotatedLeaf := [⟨⟨24537425612477901,[9, 2, 5, 1, 11, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨16605290136388933,[9, 8, 5, 1, 11, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨16956172140598426,[9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13958706148462674,[0, 2, 5, 3, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩]
def t6562 : CornerProof.Search := .done
def c6579 : Cut := ⟨6579,[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,11894985158012515),(-10878787173485114,-5439393586742557),(4464844891569077,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6579 : AnnotatedLeaf := [⟨⟨13652815838759369,[9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21149794719316734,[4, 7, 0, 9, 8, 10, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11554012381573942,[4, 0, 9, 8, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25700971098277889,[9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t6579 : CornerProof.Search := .done
def c6598 : Cut := ⟨6598,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f6598 : AnnotatedLeaf := [⟨⟨6046854813037789,[0, 9, 2, 7, 10, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27595150488203810,[0, 2, 7, 10, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6104084107144216,[0, 2, 7, 10, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨32311504629542119,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩]
def t6598 : CornerProof.Search := .done
def c6630 : Cut := ⟨6630,[(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9687242798473938,-9149062643003164),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f6630 : AnnotatedLeaf := [⟨⟨21160478029116597,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨4267919197225982,[0, 9, 6, 2, 7, 10, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨7905807288552171,[0, 9, 6, 2, 7, 1, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨38723389523033184,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t6630 : CornerProof.Search := .done
def c6632 : Cut := ⟨6632,[(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f6632 : AnnotatedLeaf := [⟨⟨22836465680902357,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6201135454134951,[0, 9, 6, 2, 7, 10, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨32016527284687854,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11003465618202772,[0, 9, 6, 2, 7, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t6632 : CornerProof.Search := .done
def cuts : List Cut := [c6468,c6471,c6475,c6476,c6489,c6491,c6492,c6530,c6532,c6533,c6542,c6543,c6558,c6562,c6579,c6598,c6630,c6632]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6468,t6468,c6468.box),(f6471,t6471,c6471.box),(f6475,t6475,c6475.box),(f6476,t6476,c6476.box),(f6489,t6489,c6489.box),(f6491,t6491,c6491.box),(f6492,t6492,c6492.box),(f6530,t6530,c6530.box),(f6532,t6532,c6532.box),(f6533,t6533,c6533.box),(f6542,t6542,c6542.box),(f6543,t6543,c6543.box),(f6558,t6558,c6558.box),(f6562,t6562,c6562.box),(f6579,t6579,c6579.box),(f6598,t6598,c6598.box),(f6630,t6630,c6630.box),(f6632,t6632,c6632.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6468 : FifthStrict.CornerKernel.rawCheck f6468 t6468 c6468.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6468 : StrictCut c6468 := physical c6468 f6468 t6468 check6468
theorem check6471 : FifthStrict.CornerKernel.rawCheck f6471 t6471 c6471.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6471 : StrictCut c6471 := physical c6471 f6471 t6471 check6471
theorem check6475 : FifthStrict.CornerKernel.rawCheck f6475 t6475 c6475.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6475 : StrictCut c6475 := physical c6475 f6475 t6475 check6475
theorem check6476 : FifthStrict.CornerKernel.rawCheck f6476 t6476 c6476.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6476 : StrictCut c6476 := physical c6476 f6476 t6476 check6476
theorem check6489 : FifthStrict.CornerKernel.rawCheck f6489 t6489 c6489.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6489 : StrictCut c6489 := physical c6489 f6489 t6489 check6489
theorem check6491 : FifthStrict.CornerKernel.rawCheck f6491 t6491 c6491.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6491 : StrictCut c6491 := physical c6491 f6491 t6491 check6491
theorem check6492 : FifthStrict.CornerKernel.rawCheck f6492 t6492 c6492.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6492 : StrictCut c6492 := physical c6492 f6492 t6492 check6492
theorem check6530 : FifthStrict.CornerKernel.rawCheck f6530 t6530 c6530.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6530 : StrictCut c6530 := physical c6530 f6530 t6530 check6530
theorem check6532 : FifthStrict.CornerKernel.rawCheck f6532 t6532 c6532.box = true := check_of_batch batchCheckOK 8 rfl
theorem area6532 : StrictCut c6532 := physical c6532 f6532 t6532 check6532
theorem check6533 : FifthStrict.CornerKernel.rawCheck f6533 t6533 c6533.box = true := check_of_batch batchCheckOK 9 rfl
theorem area6533 : StrictCut c6533 := physical c6533 f6533 t6533 check6533
theorem check6542 : FifthStrict.CornerKernel.rawCheck f6542 t6542 c6542.box = true := check_of_batch batchCheckOK 10 rfl
theorem area6542 : StrictCut c6542 := physical c6542 f6542 t6542 check6542
theorem check6543 : FifthStrict.CornerKernel.rawCheck f6543 t6543 c6543.box = true := check_of_batch batchCheckOK 11 rfl
theorem area6543 : StrictCut c6543 := physical c6543 f6543 t6543 check6543
theorem check6558 : FifthStrict.CornerKernel.rawCheck f6558 t6558 c6558.box = true := check_of_batch batchCheckOK 12 rfl
theorem area6558 : StrictCut c6558 := physical c6558 f6558 t6558 check6558
theorem check6562 : FifthStrict.CornerKernel.rawCheck f6562 t6562 c6562.box = true := check_of_batch batchCheckOK 13 rfl
theorem area6562 : StrictCut c6562 := physical c6562 f6562 t6562 check6562
theorem check6579 : FifthStrict.CornerKernel.rawCheck f6579 t6579 c6579.box = true := check_of_batch batchCheckOK 14 rfl
theorem area6579 : StrictCut c6579 := physical c6579 f6579 t6579 check6579
theorem check6598 : FifthStrict.CornerKernel.rawCheck f6598 t6598 c6598.box = true := check_of_batch batchCheckOK 15 rfl
theorem area6598 : StrictCut c6598 := physical c6598 f6598 t6598 check6598
theorem check6630 : FifthStrict.CornerKernel.rawCheck f6630 t6630 c6630.box = true := check_of_batch batchCheckOK 16 rfl
theorem area6630 : StrictCut c6630 := physical c6630 f6630 t6630 check6630
theorem check6632 : FifthStrict.CornerKernel.rawCheck f6632 t6632 c6632.box = true := check_of_batch batchCheckOK 17 rfl
theorem area6632 : StrictCut c6632 := physical c6632 f6632 t6632 check6632
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6468
  · exact area6471
  · exact area6475
  · exact area6476
  · exact area6489
  · exact area6491
  · exact area6492
  · exact area6530
  · exact area6532
  · exact area6533
  · exact area6542
  · exact area6543
  · exact area6558
  · exact area6562
  · exact area6579
  · exact area6598
  · exact area6630
  · exact area6632
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0435
