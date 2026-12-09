import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0686
def c30499 : Cut := ⟨30499,[(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-9149062643003164,-8610882487532389),(4759469388399736,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f30499 : AnnotatedLeaf := [⟨⟨16548085790758129,[0, 9, 2, 10, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨18772006811764400,[0, 8, 5, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨1440527070801182,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2728541577537599,[0, 9, 8, 5, 3, 1, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨32568432787066623,[0, 9, 8, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩]
def t30499 : CornerProof.Search := .done
def c30501 : Cut := ⟨30501,[(56593902016227524,66026219018932111),(84890853024341283,99039328528398163),(0,7074237752028440),(0,2719696793371278),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-2152720621883098,0)]⟩
def f30501 : AnnotatedLeaf := [⟨⟨6762465559604756,[0, 2, 10, 1, 11, 3, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1813560084194126,[0, 8, 2, 1, 11, 3, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20632267638873990,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨2125611908613294,[0, 8, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨40723688846641768,[0, 2, 10, 1, 11, 3, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t30501 : CornerProof.Search := .done
def c30505 : Cut := ⟨30505,[(58362461454234633,58951981266903670),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]⟩
def f30505 : AnnotatedLeaf := [⟨⟨100339911467438,[0, 5, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3105758539969186,[0, 8, 5, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16957263452860130,[0, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11291670918311759,[0, 9, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨40602561215319421,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t30505 : CornerProof.Search := .done
def c30512 : Cut := ⟨30512,[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,17678029156913308),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f30512 : AnnotatedLeaf := [⟨⟨11641401658341307,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨749367704998638,[2, 10, 1, 7, 0, 5]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨29287686454690757,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10046040689676466,[0, 9, 2, 3, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20333097530220766,[0, 9, 2, 10, 11, 7]⟩,(.rotate 5 .terminal)⟩]
def t30512 : CornerProof.Search := .done
def c30518 : Cut := ⟨30518,[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(11558711371827932,12238635570170752),(-5381801554707744,-4843621399236970),(1359848396685639,2039772595028458),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
def f30518 : AnnotatedLeaf := [⟨⟨9261542097338170,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4939822538675650,[5, 10, 1, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20684189077913721,[0, 9, 5, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨20067914054946145,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17104126269054246,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t30518 : CornerProof.Search := .done
def c30534 : Cut := ⟨30534,[(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-9149062643003164,-8610882487532389),(4759469388399736,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f30534 : AnnotatedLeaf := [⟨⟨5623596858716312,[0, 8, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨3184309600909532,[0, 9, 8, 5, 10, 1, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21744251524606708,[0, 8, 5, 10, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨17796275831077258,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23709160222618124,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t30534 : CornerProof.Search := .done
def c30538 : Cut := ⟨30538,[(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8072702332061615,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-10225422953944712),(1359848396685639,4079545190056917),(-3229080932824647,-1076360310941549)]⟩
def f30538 : AnnotatedLeaf := [⟨⟨9733103791874885,[0, 8, 5, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨6195372942477517,[5, 10, 11, 7, 12, 0]⟩,.terminal⟩,⟨⟨3440609462328106,[0, 9, 5, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨31869742971083388,[0, 9, 8, 5, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20818764870164037,[2, 10, 11, 7, 0, 9]⟩,(.rotate 1 .terminal)⟩]
def t30538 : CornerProof.Search := .done
def c30541 : Cut := ⟨30541,[(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f30541 : AnnotatedLeaf := [⟨⟨9733103791874885,[0, 8, 5, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6195372942477517,[5, 10, 11, 7, 12, 0]⟩,.terminal⟩,⟨⟨3440609462328106,[0, 9, 5, 1, 3, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨31869742971083388,[0, 9, 8, 5, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨20818764870164037,[2, 10, 11, 7, 0, 9]⟩,(.rotate 3 .terminal)⟩]
def t30541 : CornerProof.Search := .done
def c30588 : Cut := ⟨30588,[(63668139768255964,66026219018932111),(84890853024341283,86659412462348393),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f30588 : AnnotatedLeaf := [⟨⟨577753537598057,[0, 9, 5, 1, 3, 7, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨28810774781760205,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12032292416661261,[0, 9, 8, 5, 1, 3, 7, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21915016370890615,[0, 2, 10, 1, 3, 7, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8721756931017795,[0, 8, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t30588 : CornerProof.Search := .done
def c30628 : Cut := ⟨30628,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,10611356628042660),(-17678029156913310,-16998104958570491),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,6458161865649291)]⟩
def f30628 : AnnotatedLeaf := [⟨⟨10316268845052088,[4, 7, 12, 0, 2, 1, 11, 6]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25496386808909096,[4, 7, 12, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨18124506476339609,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5487745745551481,[9, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12632686162075660,[9, 8, 10, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def t30628 : CornerProof.Search := .done
def c30629 : Cut := ⟨30629,[(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(3537118876014220,10611356628042660),(-19037877553598949,-18357953355256130),(10225422953944710,10763603109415485),(-16318180760227671,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f30629 : AnnotatedLeaf := [⟨⟨2342593246864165,[4, 7, 2, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5073593859127361,[2, 1, 11, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨38100401758720223,[2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨5801324470076261,[9, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20739680703139924,[9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t30629 : CornerProof.Search := .done
def c30630 : Cut := ⟨30630,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,14148475504056880),(-17678029156913310,-16998104958570491),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f30630 : AnnotatedLeaf := [⟨⟨10316268845052088,[4, 7, 12, 0, 2, 1, 11, 6]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25496386808909096,[4, 7, 12, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨18124506476339609,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5487745745551481,[9, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12632686162075660,[9, 8, 10, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def t30630 : CornerProof.Search := .done
def c30676 : Cut := ⟨30676,[(0,1179039625338073),(116724922908469264,120262041784483484),(3537118876014220,10611356628042660),(-12238635570170754,-11558711371827934),(10225422953944710,10763603109415485),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f30676 : AnnotatedLeaf := [⟨⟨1590058178261996,[4, 12, 0, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9455027401853924,[9, 1, 6, 4, 12]⟩,.terminal⟩,⟨⟨22754583322147733,[4, 0, 5, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨34313376785589674,[4, 7, 12, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3944548350074606,[9, 5, 10, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def t30676 : CornerProof.Search := .done
def c30677 : Cut := ⟨30677,[(0,1179039625338073),(116724922908469264,120262041784483484),(3537118876014220,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f30677 : AnnotatedLeaf := [⟨⟨1590058178261996,[4, 12, 0, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9455027401853924,[9, 1, 6, 4, 12]⟩,.terminal⟩,⟨⟨22754583322147733,[4, 0, 5, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨34313376785589674,[4, 7, 12, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3944548350074606,[9, 5, 10, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def t30677 : CornerProof.Search := .done
def c30699 : Cut := ⟨30699,[(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,14148475504056880),(-2719696793371279,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,10763603109415485),(0,5439393586742556),(0,8610882487532388)]⟩
def f30699 : AnnotatedLeaf := [⟨⟨13442782494119989,[0, 2, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨299186877440366,[0, 8, 3, 11, 4, 7, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨42049631978909849,[0, 8, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨149323438915323,[0, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨16116669248542407,[0, 8, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t30699 : CornerProof.Search := .done
def c30706 : Cut := ⟨30706,[(9432317002704587,14148475504056880),(123799160660497704,134410517288540364),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]⟩
def f30706 : AnnotatedLeaf := [⟨⟨36895422101185487,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 4 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨3365913692216652,[0, 2, 3, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨673165574324430,[0, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7390583889908347,[0, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨23732508780293018,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t30706 : CornerProof.Search := .done
def c30707 : Cut := ⟨30707,[(9432317002704587,14148475504056880),(123799160660497704,134410517288540364),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]⟩
def f30707 : AnnotatedLeaf := [⟨⟨36895422101185487,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 4 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨3365913692216652,[0, 2, 3, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨673165574324430,[0, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7390583889908347,[0, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨23732508780293018,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t30707 : CornerProof.Search := .done
def c30708 : Cut := ⟨30708,[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f30708 : AnnotatedLeaf := [⟨⟨36895422101185487,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨3365913692216652,[0, 2, 3, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨673165574324430,[0, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7390583889908347,[0, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨23732508780293018,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t30708 : CornerProof.Search := .done
def cuts : List Cut := [c30499,c30501,c30505,c30512,c30518,c30534,c30538,c30541,c30588,c30628,c30629,c30630,c30676,c30677,c30699,c30706,c30707,c30708]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30499,t30499,c30499.box),(f30501,t30501,c30501.box),(f30505,t30505,c30505.box),(f30512,t30512,c30512.box),(f30518,t30518,c30518.box),(f30534,t30534,c30534.box),(f30538,t30538,c30538.box),(f30541,t30541,c30541.box),(f30588,t30588,c30588.box),(f30628,t30628,c30628.box),(f30629,t30629,c30629.box),(f30630,t30630,c30630.box),(f30676,t30676,c30676.box),(f30677,t30677,c30677.box),(f30699,t30699,c30699.box),(f30706,t30706,c30706.box),(f30707,t30707,c30707.box),(f30708,t30708,c30708.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30499 : FifthStrict.CornerKernel.rawCheck f30499 t30499 c30499.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30499 : StrictCut c30499 := physical c30499 f30499 t30499 check30499
theorem check30501 : FifthStrict.CornerKernel.rawCheck f30501 t30501 c30501.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30501 : StrictCut c30501 := physical c30501 f30501 t30501 check30501
theorem check30505 : FifthStrict.CornerKernel.rawCheck f30505 t30505 c30505.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30505 : StrictCut c30505 := physical c30505 f30505 t30505 check30505
theorem check30512 : FifthStrict.CornerKernel.rawCheck f30512 t30512 c30512.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30512 : StrictCut c30512 := physical c30512 f30512 t30512 check30512
theorem check30518 : FifthStrict.CornerKernel.rawCheck f30518 t30518 c30518.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30518 : StrictCut c30518 := physical c30518 f30518 t30518 check30518
theorem check30534 : FifthStrict.CornerKernel.rawCheck f30534 t30534 c30534.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30534 : StrictCut c30534 := physical c30534 f30534 t30534 check30534
theorem check30538 : FifthStrict.CornerKernel.rawCheck f30538 t30538 c30538.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30538 : StrictCut c30538 := physical c30538 f30538 t30538 check30538
theorem check30541 : FifthStrict.CornerKernel.rawCheck f30541 t30541 c30541.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30541 : StrictCut c30541 := physical c30541 f30541 t30541 check30541
theorem check30588 : FifthStrict.CornerKernel.rawCheck f30588 t30588 c30588.box = true := check_of_batch batchCheckOK 8 rfl
theorem area30588 : StrictCut c30588 := physical c30588 f30588 t30588 check30588
theorem check30628 : FifthStrict.CornerKernel.rawCheck f30628 t30628 c30628.box = true := check_of_batch batchCheckOK 9 rfl
theorem area30628 : StrictCut c30628 := physical c30628 f30628 t30628 check30628
theorem check30629 : FifthStrict.CornerKernel.rawCheck f30629 t30629 c30629.box = true := check_of_batch batchCheckOK 10 rfl
theorem area30629 : StrictCut c30629 := physical c30629 f30629 t30629 check30629
theorem check30630 : FifthStrict.CornerKernel.rawCheck f30630 t30630 c30630.box = true := check_of_batch batchCheckOK 11 rfl
theorem area30630 : StrictCut c30630 := physical c30630 f30630 t30630 check30630
theorem check30676 : FifthStrict.CornerKernel.rawCheck f30676 t30676 c30676.box = true := check_of_batch batchCheckOK 12 rfl
theorem area30676 : StrictCut c30676 := physical c30676 f30676 t30676 check30676
theorem check30677 : FifthStrict.CornerKernel.rawCheck f30677 t30677 c30677.box = true := check_of_batch batchCheckOK 13 rfl
theorem area30677 : StrictCut c30677 := physical c30677 f30677 t30677 check30677
theorem check30699 : FifthStrict.CornerKernel.rawCheck f30699 t30699 c30699.box = true := check_of_batch batchCheckOK 14 rfl
theorem area30699 : StrictCut c30699 := physical c30699 f30699 t30699 check30699
theorem check30706 : FifthStrict.CornerKernel.rawCheck f30706 t30706 c30706.box = true := check_of_batch batchCheckOK 15 rfl
theorem area30706 : StrictCut c30706 := physical c30706 f30706 t30706 check30706
theorem check30707 : FifthStrict.CornerKernel.rawCheck f30707 t30707 c30707.box = true := check_of_batch batchCheckOK 16 rfl
theorem area30707 : StrictCut c30707 := physical c30707 f30707 t30707 check30707
theorem check30708 : FifthStrict.CornerKernel.rawCheck f30708 t30708 c30708.box = true := check_of_batch batchCheckOK 17 rfl
theorem area30708 : StrictCut c30708 := physical c30708 f30708 t30708 check30708
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30499
  · exact area30501
  · exact area30505
  · exact area30512
  · exact area30518
  · exact area30534
  · exact area30538
  · exact area30541
  · exact area30588
  · exact area30628
  · exact area30629
  · exact area30630
  · exact area30676
  · exact area30677
  · exact area30699
  · exact area30706
  · exact area30707
  · exact area30708
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0686
