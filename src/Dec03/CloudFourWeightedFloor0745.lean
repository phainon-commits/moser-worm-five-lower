import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0745
def c31889 : Cut := ⟨31889,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(5305678314021330,10611356628042660),(2719696793371278,3399620991714097),(-9687242798473938,-8610882487532389),(-2039772595028460,-1359848396685640),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f31889 : AnnotatedLeaf := [⟨⟨198496693809813,[0, 9, 6, 2, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨49626713482640,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨304929290919508,[0, 6, 2, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16673465827047384,[0, 6, 2, 7, 1, 4, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨16131759894042040,[0, 6, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨38699315618626549,[0, 6, 2, 7, 1, 5]⟩,.terminal⟩]
def t31889 : CornerProof.Search := .done
def c31890 : Cut := ⟨31890,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(5305678314021330,10611356628042660),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(-1359848396685640,-679924198342820),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f31890 : AnnotatedLeaf := [⟨⟨7854085924964730,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7511940255856135,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14911991785645074,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2272589219926135,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12462251925315199,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨27044734926220661,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31890 : CornerProof.Search := .done
def c31891 : Cut := ⟨31891,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,10611356628042660),(2719696793371278,4079545190056917),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f31891 : AnnotatedLeaf := [⟨⟨7854085924964730,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7511940255856135,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14911991785645074,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2272589219926135,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨12462251925315199,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨27044734926220661,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t31891 : CornerProof.Search := .done
def c31893 : Cut := ⟨31893,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(0,679924198342819),(-10763603109415486,-8610882487532389),(-4419507289228328,-4079545190056918),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f31893 : AnnotatedLeaf := [⟨⟨18010173772743540,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨74258953535786,[0, 9, 6, 2, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11633944345876728,[0, 9, 6, 2, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2879965996993744,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19099020295637575,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20360230673140560,[0, 9, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t31893 : CornerProof.Search := .done
def c31956 : Cut := ⟨31956,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(-2719696793371279,-2039772595028460),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f31956 : AnnotatedLeaf := [⟨⟨3152255356694566,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7276898976805779,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5851701513483543,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14235424589155462,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨16612543509249841,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨24928770092538741,[0, 9, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t31956 : CornerProof.Search := .done
def c31980 : Cut := ⟨31980,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,8842797190035550),(12238635570170752,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f31980 : AnnotatedLeaf := [⟨⟨16275207252192905,[0, 9, 6, 2, 7, 10, 1, 3, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2815172310022826,[0, 9, 6, 2, 1, 11, 8, 4, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5096194213998005,[0, 9, 2, 7, 1, 11, 8, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11923058208265881,[0, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19645866798297424,[0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16302095255150893,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.rotate 7 .terminal)⟩]
def t31980 : CornerProof.Search := .done
def c32216 : Cut := ⟨32216,[(70742377520284405,73100456770960552),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-10225422953944712,-9687242798473938),(10878787173485113,11558711371827932),(-12916323731298583,-12378143575827809),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f32216 : AnnotatedLeaf := [⟨⟨10314507036877861,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1255700709747657,[0, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20581828959739836,[0, 9, 5, 3, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨11397830417246482,[0, 9, 8, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24635227943713700,[0, 9, 8, 5, 10, 11, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨3872498970602398,[5, 10, 3, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t32216 : CornerProof.Search := .done
def c32219 : Cut := ⟨32219,[(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(7074237752028440,10611356628042660),(16468949746536988,19037877553598947),(-10494513031680099,-10225422953944712),(9518938776799473,10878787173485113),(-12916323731298583,-12647233653563196),(2719696793371278,5439393586742556),(-4223014561946209,-2152720621883098)]⟩
def f32219 : AnnotatedLeaf := [⟨⟨11245906912919581,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨17788309864064331,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1294754699442361,[2, 5, 10, 1, 7, 0, 9]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10782802556333712,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27148064651276591,[0, 9, 2, 1, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3797755353891357,[0, 8, 2, 1, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t32219 : CornerProof.Search := .done
def c32220 : Cut := ⟨32220,[(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(11949646607697806,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f32220 : AnnotatedLeaf := [⟨⟨11245906912919581,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨17788309864064331,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1294754699442361,[2, 5, 10, 1, 7, 0, 9]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10782802556333712,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27148064651276591,[0, 9, 2, 1, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3797755353891357,[0, 8, 2, 1, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t32220 : CornerProof.Search := .done
def c32287 : Cut := ⟨32287,[(66026219018932111,66615738831601147),(155633230544625685,157401789982632795),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-13185413809033971,-12916323731298583),(-16998104958570491,-16318180760227671),(-16693252786986072,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f32287 : AnnotatedLeaf := [⟨⟨16150651249602723,[8, 5, 1, 11, 0, 4, 9]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2916094017319699,[8, 5, 10, 1, 0, 4, 9]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8145216410957772,[2, 1, 11, 6, 0, 4, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨32600630825702910,[0, 9, 7, 2, 10, 1, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1796573153104470,[2, 10, 1, 11, 6, 0, 4, 7]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10448428381240359,[4, 9, 8, 5, 10, 1, 11, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t32287 : CornerProof.Search := .done
def c32437 : Cut := ⟨32437,[(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]⟩
def f32437 : AnnotatedLeaf := [⟨⟨7180993201540964,[0, 9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1987885702999313,[4, 12, 0, 2, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5999804368665355,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14750552006568901,[0, 9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13057883816089563,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨29080474942063837,[0, 9, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t32437 : CornerProof.Search := .done
def c32490 : Cut := ⟨32490,[(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(0,1359848396685639),(11839963420357033,12916323731298582),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f32490 : AnnotatedLeaf := [⟨⟨8270945383338910,[9, 5, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10311742331109813,[9, 1, 4, 7, 12]⟩,.terminal⟩,⟨⟨17078903156779616,[7, 0, 8, 5, 1, 11, 4]⟩,.terminal⟩,⟨⟨395546399470744,[9, 10, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22668185690435506,[0, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨13332271076793344,[0, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def t32490 : CornerProof.Search := .done
def c32754 : Cut := ⟨32754,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-2152720621883098,-1076360310941549)]⟩
def f32754 : AnnotatedLeaf := [⟨⟨2082188270938169,[0, 9, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6898771499164286,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11557200197980167,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26137359788405954,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20522821500385335,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨4859252781054022,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t32754 : CornerProof.Search := .done
def c32756 : Cut := ⟨32756,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f32756 : AnnotatedLeaf := [⟨⟨2082188270938169,[0, 9, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6898771499164286,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11557200197980167,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26137359788405954,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20522821500385335,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4859252781054022,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t32756 : CornerProof.Search := .done
def c32765 : Cut := ⟨32765,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(-8839014578456656,-8159090380113836),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-3229080932824647,-1356333607392454),(-4079545190056918,-3399620991714099),(-538180155470775,0)]⟩
def f32765 : AnnotatedLeaf := [⟨⟨17727015620420767,[0, 9, 2, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8124621566072819,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨10103589209028070,[0, 9, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13965840008353457,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨6321014581180323,[0, 9, 6, 2, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15815513052872496,[0, 9, 6, 2, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t32765 : CornerProof.Search := .done
def c32775 : Cut := ⟨32775,[(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]⟩
def f32775 : AnnotatedLeaf := [⟨⟨81596290187888,[0, 9, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨7845458124642142,[2, 1, 11, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8035194056557057,[2, 7, 1, 3, 4, 12, 0, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨24155622421785663,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨9047852428962786,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22891870715792396,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t32775 : CornerProof.Search := .done
def c32803 : Cut := ⟨32803,[(58951981266903670,60131020892241743),(334257733783343802,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,0)]⟩
def f32803 : AnnotatedLeaf := [⟨⟨6932271362862895,[2, 10, 1, 5, 0]⟩,.terminal⟩,⟨⟨24727360423162624,[2, 10, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10650082855192193,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10972085184517601,[0, 9, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2474309845021885,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨16301484367170735,[2, 7, 10, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t32803 : CornerProof.Search := .done
def c32804 : Cut := ⟨32804,[(58951981266903670,60131020892241743),(334257733783343802,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]⟩
def f32804 : AnnotatedLeaf := [⟨⟨6932271362862895,[2, 10, 1, 5, 0]⟩,.terminal⟩,⟨⟨24727360423162624,[2, 10, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10650082855192193,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10972085184517601,[0, 9, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2474309845021885,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨16301484367170735,[2, 7, 10, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t32804 : CornerProof.Search := .done
def cuts : List Cut := [c31889,c31890,c31891,c31893,c31956,c31980,c32216,c32219,c32220,c32287,c32437,c32490,c32754,c32756,c32765,c32775,c32803,c32804]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31889,t31889,c31889.box),(f31890,t31890,c31890.box),(f31891,t31891,c31891.box),(f31893,t31893,c31893.box),(f31956,t31956,c31956.box),(f31980,t31980,c31980.box),(f32216,t32216,c32216.box),(f32219,t32219,c32219.box),(f32220,t32220,c32220.box),(f32287,t32287,c32287.box),(f32437,t32437,c32437.box),(f32490,t32490,c32490.box),(f32754,t32754,c32754.box),(f32756,t32756,c32756.box),(f32765,t32765,c32765.box),(f32775,t32775,c32775.box),(f32803,t32803,c32803.box),(f32804,t32804,c32804.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31889 : FifthStrict.CornerKernel.rawCheck f31889 t31889 c31889.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31889 : StrictCut c31889 := physical c31889 f31889 t31889 check31889
theorem check31890 : FifthStrict.CornerKernel.rawCheck f31890 t31890 c31890.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31890 : StrictCut c31890 := physical c31890 f31890 t31890 check31890
theorem check31891 : FifthStrict.CornerKernel.rawCheck f31891 t31891 c31891.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31891 : StrictCut c31891 := physical c31891 f31891 t31891 check31891
theorem check31893 : FifthStrict.CornerKernel.rawCheck f31893 t31893 c31893.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31893 : StrictCut c31893 := physical c31893 f31893 t31893 check31893
theorem check31956 : FifthStrict.CornerKernel.rawCheck f31956 t31956 c31956.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31956 : StrictCut c31956 := physical c31956 f31956 t31956 check31956
theorem check31980 : FifthStrict.CornerKernel.rawCheck f31980 t31980 c31980.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31980 : StrictCut c31980 := physical c31980 f31980 t31980 check31980
theorem check32216 : FifthStrict.CornerKernel.rawCheck f32216 t32216 c32216.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32216 : StrictCut c32216 := physical c32216 f32216 t32216 check32216
theorem check32219 : FifthStrict.CornerKernel.rawCheck f32219 t32219 c32219.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32219 : StrictCut c32219 := physical c32219 f32219 t32219 check32219
theorem check32220 : FifthStrict.CornerKernel.rawCheck f32220 t32220 c32220.box = true := check_of_batch batchCheckOK 8 rfl
theorem area32220 : StrictCut c32220 := physical c32220 f32220 t32220 check32220
theorem check32287 : FifthStrict.CornerKernel.rawCheck f32287 t32287 c32287.box = true := check_of_batch batchCheckOK 9 rfl
theorem area32287 : StrictCut c32287 := physical c32287 f32287 t32287 check32287
theorem check32437 : FifthStrict.CornerKernel.rawCheck f32437 t32437 c32437.box = true := check_of_batch batchCheckOK 10 rfl
theorem area32437 : StrictCut c32437 := physical c32437 f32437 t32437 check32437
theorem check32490 : FifthStrict.CornerKernel.rawCheck f32490 t32490 c32490.box = true := check_of_batch batchCheckOK 11 rfl
theorem area32490 : StrictCut c32490 := physical c32490 f32490 t32490 check32490
theorem check32754 : FifthStrict.CornerKernel.rawCheck f32754 t32754 c32754.box = true := check_of_batch batchCheckOK 12 rfl
theorem area32754 : StrictCut c32754 := physical c32754 f32754 t32754 check32754
theorem check32756 : FifthStrict.CornerKernel.rawCheck f32756 t32756 c32756.box = true := check_of_batch batchCheckOK 13 rfl
theorem area32756 : StrictCut c32756 := physical c32756 f32756 t32756 check32756
theorem check32765 : FifthStrict.CornerKernel.rawCheck f32765 t32765 c32765.box = true := check_of_batch batchCheckOK 14 rfl
theorem area32765 : StrictCut c32765 := physical c32765 f32765 t32765 check32765
theorem check32775 : FifthStrict.CornerKernel.rawCheck f32775 t32775 c32775.box = true := check_of_batch batchCheckOK 15 rfl
theorem area32775 : StrictCut c32775 := physical c32775 f32775 t32775 check32775
theorem check32803 : FifthStrict.CornerKernel.rawCheck f32803 t32803 c32803.box = true := check_of_batch batchCheckOK 16 rfl
theorem area32803 : StrictCut c32803 := physical c32803 f32803 t32803 check32803
theorem check32804 : FifthStrict.CornerKernel.rawCheck f32804 t32804 c32804.box = true := check_of_batch batchCheckOK 17 rfl
theorem area32804 : StrictCut c32804 := physical c32804 f32804 t32804 check32804
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31889
  · exact area31890
  · exact area31891
  · exact area31893
  · exact area31956
  · exact area31980
  · exact area32216
  · exact area32219
  · exact area32220
  · exact area32287
  · exact area32437
  · exact area32490
  · exact area32754
  · exact area32756
  · exact area32765
  · exact area32775
  · exact area32803
  · exact area32804
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0745
