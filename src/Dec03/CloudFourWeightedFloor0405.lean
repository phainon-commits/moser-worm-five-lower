import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0405
def c2792 : Cut := ⟨2792,[(71190887830720333,71232063598742005),(344728080908981231,344769256677002903),(3597886077638097,3721413381703116),(-13935491528299065,-13647261152147355),(-7534522176590841,-7334798065236749),(-14361341137461124,-14073110761309414),(-9106757289762995,-8818526913611285),(-5439393586742557,-3417015353110497),(-2152720621883098,0)]⟩
def f2792 : AnnotatedLeaf := [⟨⟨4332897492937653,[12, 0, 9, 6, 2, 7, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7039181846042682,[4, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨8797262769160814,[6, 2, 7, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨51888251929786784,[12, 0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩]
def t2792 : CornerProof.Search := .done
def c2806 : Cut := ⟨2806,[(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f2806 : AnnotatedLeaf := [⟨⟨20529883072543458,[0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6869908757814800,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6209987873677699,[6, 2, 7, 10, 1, 11, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨38447814333891977,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t2806 : CornerProof.Search := .done
def c2820 : Cut := ⟨2820,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,14148475504056880),(-8839014578456656,-8159090380113836),(-8610882487532389,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f2820 : AnnotatedLeaf := [⟨⟨12066189677990989,[0, 6, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨16834437608885186,[0, 6, 2, 1, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨27737038303990360,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨15419928447061399,[2, 1, 5, 0, 6]⟩,.terminal⟩]
def t2820 : CornerProof.Search := .done
def c2823 : Cut := ⟨2823,[(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(1768559438007110,7074237752028440),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10198862975142295,-9518938776799475),(-9687242798473938,-9149062643003164),(-3399620991714099,0),(-3229080932824647,-1076360310941549)]⟩
def f2823 : AnnotatedLeaf := [⟨⟨348101949825813,[0, 9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨38558515296190020,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4052317107204661,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨29098659684707440,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t2823 : CornerProof.Search := .done
def c2829 : Cut := ⟨2829,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-6458161865649292,-5919981710178518),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f2829 : AnnotatedLeaf := [⟨⟨10276163749938398,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2374868419694505,[0, 6, 2, 1, 3, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11508424412575894,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨47898137455719136,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t2829 : CornerProof.Search := .done
def c2841 : Cut := ⟨2841,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]⟩
def f2841 : AnnotatedLeaf := [⟨⟨14801242088766938,[4, 0, 6, 2, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8662244636159465,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35038227470677659,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13555879842323872,[2, 7, 1, 8, 4, 12, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t2841 : CornerProof.Search := .done
def c2857 : Cut := ⟨2857,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f2857 : AnnotatedLeaf := [⟨⟨27465523416158002,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1926230561397368,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨35860644066035405,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6805195994337158,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t2857 : CornerProof.Search := .done
def c2860 : Cut := ⟨2860,[(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-5439393586742557,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f2860 : AnnotatedLeaf := [⟨⟨2471562144846031,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨34151004725200399,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5850646452043341,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨29584380715838163,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t2860 : CornerProof.Search := .done
def c2873 : Cut := ⟨2873,[(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,10611356628042660),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3229080932824647,0)]⟩
def f2873 : AnnotatedLeaf := [⟨⟨17887422958611412,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1471416071725,[0, 9, 6, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10695944137786358,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨43472755525458438,[0, 9, 6, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t2873 : CornerProof.Search := .done
def c2876 : Cut := ⟨2876,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(0,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f2876 : AnnotatedLeaf := [⟨⟨171718938970592,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨46002204184308751,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10155820712267804,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨15727850202380787,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t2876 : CornerProof.Search := .done
def c2885 : Cut := ⟨2885,[(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(0,7074237752028440),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,8159090380113834),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,0)]⟩
def f2885 : AnnotatedLeaf := [⟨⟨23114623558329071,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4822370533891272,[0, 6, 2, 1, 8, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17015638534769354,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27104961410938236,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t2885 : CornerProof.Search := .done
def c2894 : Cut := ⟨2894,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(8839014578456653,9518938776799473),(-4305441243766195,-4036351166030808),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f2894 : AnnotatedLeaf := [⟨⟨633683848823079,[0, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17315577171772742,[0, 9, 6, 2, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21934649377200321,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨32173683640131792,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4, 5]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t2894 : CornerProof.Search := .done
def c2895 : Cut := ⟨2895,[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(8839014578456653,9518938776799473),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f2895 : AnnotatedLeaf := [⟨⟨13965099112170818,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨19186823501965930,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1220895235723570,[0, 9, 6, 2, 1, 3, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨37684776188067616,[0, 6, 2, 7, 10, 1, 11, 3, 8, 5]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t2895 : CornerProof.Search := .done
def c2909 : Cut := ⟨2909,[(70742377520284405,71921417145622478),(342216251254375798,343100530973379353),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-9149062643003164,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-9687242798473938),(1359848396685639,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f2909 : AnnotatedLeaf := [⟨⟨19695036090173569,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22776894348097615,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2143274950025360,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨27442388649631391,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t2909 : CornerProof.Search := .done
def c2919 : Cut := ⟨2919,[(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-11920737100969790,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]⟩
def f2919 : AnnotatedLeaf := [⟨⟨4361625630701477,[0, 2, 7, 3, 11, 8]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨13546473227825379,[0, 6, 2, 10, 11, 8, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨34665346571238763,[0, 6, 2, 7, 10, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19484148608162315,[0, 9, 2, 7, 10, 11, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t2919 : CornerProof.Search := .done
def c2922 : Cut := ⟨2922,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]⟩
def f2922 : AnnotatedLeaf := [⟨⟨3351111188903816,[10, 11, 6, 2, 1, 8]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13005781576972007,[2, 7, 1, 3, 10, 11, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10545967846373107,[10, 11, 6, 2, 1, 3]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨45154733425679003,[11, 6, 2, 7, 1, 8, 5, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t2922 : CornerProof.Search := .done
def c2923 : Cut := ⟨2923,[(0,4716158501352293),(431528502873734856,438602740625763297),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,15774507654363385),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]⟩
def f2923 : AnnotatedLeaf := [⟨⟨318895998504026,[8, 11, 2, 6, 12, 1, 7]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨15959912852629289,[0, 6, 12, 1, 9, 4, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨46303020257894925,[0, 6, 12, 1, 9, 7, 8, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨9475764928899694,[8, 11, 2, 6, 12, 1, 9]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩]
def t2923 : CornerProof.Search := .done
def c2928 : Cut := ⟨2928,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f2928 : AnnotatedLeaf := [⟨⟨14470997725306880,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10737525167165258,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20463014829792344,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26386056315663452,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t2928 : CornerProof.Search := .done
def cuts : List Cut := [c2792,c2806,c2820,c2823,c2829,c2841,c2857,c2860,c2873,c2876,c2885,c2894,c2895,c2909,c2919,c2922,c2923,c2928]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2792,t2792,c2792.box),(f2806,t2806,c2806.box),(f2820,t2820,c2820.box),(f2823,t2823,c2823.box),(f2829,t2829,c2829.box),(f2841,t2841,c2841.box),(f2857,t2857,c2857.box),(f2860,t2860,c2860.box),(f2873,t2873,c2873.box),(f2876,t2876,c2876.box),(f2885,t2885,c2885.box),(f2894,t2894,c2894.box),(f2895,t2895,c2895.box),(f2909,t2909,c2909.box),(f2919,t2919,c2919.box),(f2922,t2922,c2922.box),(f2923,t2923,c2923.box),(f2928,t2928,c2928.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2792 : FifthStrict.CornerKernel.rawCheck f2792 t2792 c2792.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2792 : StrictCut c2792 := physical c2792 f2792 t2792 check2792
theorem check2806 : FifthStrict.CornerKernel.rawCheck f2806 t2806 c2806.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2806 : StrictCut c2806 := physical c2806 f2806 t2806 check2806
theorem check2820 : FifthStrict.CornerKernel.rawCheck f2820 t2820 c2820.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2820 : StrictCut c2820 := physical c2820 f2820 t2820 check2820
theorem check2823 : FifthStrict.CornerKernel.rawCheck f2823 t2823 c2823.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2823 : StrictCut c2823 := physical c2823 f2823 t2823 check2823
theorem check2829 : FifthStrict.CornerKernel.rawCheck f2829 t2829 c2829.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2829 : StrictCut c2829 := physical c2829 f2829 t2829 check2829
theorem check2841 : FifthStrict.CornerKernel.rawCheck f2841 t2841 c2841.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2841 : StrictCut c2841 := physical c2841 f2841 t2841 check2841
theorem check2857 : FifthStrict.CornerKernel.rawCheck f2857 t2857 c2857.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2857 : StrictCut c2857 := physical c2857 f2857 t2857 check2857
theorem check2860 : FifthStrict.CornerKernel.rawCheck f2860 t2860 c2860.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2860 : StrictCut c2860 := physical c2860 f2860 t2860 check2860
theorem check2873 : FifthStrict.CornerKernel.rawCheck f2873 t2873 c2873.box = true := check_of_batch batchCheckOK 8 rfl
theorem area2873 : StrictCut c2873 := physical c2873 f2873 t2873 check2873
theorem check2876 : FifthStrict.CornerKernel.rawCheck f2876 t2876 c2876.box = true := check_of_batch batchCheckOK 9 rfl
theorem area2876 : StrictCut c2876 := physical c2876 f2876 t2876 check2876
theorem check2885 : FifthStrict.CornerKernel.rawCheck f2885 t2885 c2885.box = true := check_of_batch batchCheckOK 10 rfl
theorem area2885 : StrictCut c2885 := physical c2885 f2885 t2885 check2885
theorem check2894 : FifthStrict.CornerKernel.rawCheck f2894 t2894 c2894.box = true := check_of_batch batchCheckOK 11 rfl
theorem area2894 : StrictCut c2894 := physical c2894 f2894 t2894 check2894
theorem check2895 : FifthStrict.CornerKernel.rawCheck f2895 t2895 c2895.box = true := check_of_batch batchCheckOK 12 rfl
theorem area2895 : StrictCut c2895 := physical c2895 f2895 t2895 check2895
theorem check2909 : FifthStrict.CornerKernel.rawCheck f2909 t2909 c2909.box = true := check_of_batch batchCheckOK 13 rfl
theorem area2909 : StrictCut c2909 := physical c2909 f2909 t2909 check2909
theorem check2919 : FifthStrict.CornerKernel.rawCheck f2919 t2919 c2919.box = true := check_of_batch batchCheckOK 14 rfl
theorem area2919 : StrictCut c2919 := physical c2919 f2919 t2919 check2919
theorem check2922 : FifthStrict.CornerKernel.rawCheck f2922 t2922 c2922.box = true := check_of_batch batchCheckOK 15 rfl
theorem area2922 : StrictCut c2922 := physical c2922 f2922 t2922 check2922
theorem check2923 : FifthStrict.CornerKernel.rawCheck f2923 t2923 c2923.box = true := check_of_batch batchCheckOK 16 rfl
theorem area2923 : StrictCut c2923 := physical c2923 f2923 t2923 check2923
theorem check2928 : FifthStrict.CornerKernel.rawCheck f2928 t2928 c2928.box = true := check_of_batch batchCheckOK 17 rfl
theorem area2928 : StrictCut c2928 := physical c2928 f2928 t2928 check2928
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2792
  · exact area2806
  · exact area2820
  · exact area2823
  · exact area2829
  · exact area2841
  · exact area2857
  · exact area2860
  · exact area2873
  · exact area2876
  · exact area2885
  · exact area2894
  · exact area2895
  · exact area2909
  · exact area2919
  · exact area2922
  · exact area2923
  · exact area2928
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0405
