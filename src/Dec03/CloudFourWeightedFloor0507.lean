import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0507
def c19808 : Cut := ⟨19808,[(66026219018932111,68384298269608258),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-2039772595028460,-1359848396685640),(-9687242798473938,-9149062643003164),(-5439393586742557,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f19808 : AnnotatedLeaf := [⟨⟨30987577154615949,[2, 7, 10, 1, 8, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14058646514629819,[2, 7, 10, 1, 8, 5, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨679435090088323,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26331935278593843,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t19808 : CornerProof.Search := .done
def c19815 : Cut := ⟨19815,[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-8610882487532389,-8072702332061615),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f19815 : AnnotatedLeaf := [⟨⟨8707847509525466,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11462947063538707,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨8608442329167887,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨43278357135695874,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19815 : CornerProof.Search := .done
def c19816 : Cut := ⟨19816,[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-8610882487532389,-8072702332061615),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,0)]⟩
def f19816 : AnnotatedLeaf := [⟨⟨12220671155823406,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12717991053092294,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨33023118223513267,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨14095813605498967,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t19816 : CornerProof.Search := .done
def c19822 : Cut := ⟨19822,[(71331897332953441,71921417145622478),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-1359848396685640,0),(-8610882487532389,-8072702332061615),(-5439393586742557,-4079545190056918),(-10225422953944712,-9956332876209325),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f19822 : AnnotatedLeaf := [⟨⟨8707847509525466,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11462947063538707,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨8608442329167887,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨43278357135695874,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19822 : CornerProof.Search := .done
def c19823 : Cut := ⟨19823,[(71331897332953441,71921417145622478),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-1359848396685640,0),(-8610882487532389,-8072702332061615),(-5439393586742557,-4079545190056918),(-9956332876209325,-9687242798473938),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f19823 : AnnotatedLeaf := [⟨⟨8707847509525466,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11462947063538707,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨8608442329167887,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨43278357135695874,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19823 : CornerProof.Search := .done
def c19833 : Cut := ⟨19833,[(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-9687242798473938,-9149062643003164),(-5439393586742557,0),(-10225422953944712,-9687242798473938),(0,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f19833 : AnnotatedLeaf := [⟨⟨13829583335459944,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24152409133339107,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨33343268351418406,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨732333217710477,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19833 : CornerProof.Search := .done
def c19847 : Cut := ⟨19847,[(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,2719696793371278),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f19847 : AnnotatedLeaf := [⟨⟨8960626774389616,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14908041675309500,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨28417206219130614,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19771719369098204,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t19847 : CornerProof.Search := .done
def c19850 : Cut := ⟨19850,[(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(0,2719696793371278),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f19850 : AnnotatedLeaf := [⟨⟨26684570948822072,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4384978780738208,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24684557300239930,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16303487008127724,[0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19850 : CornerProof.Search := .done
def c19853 : Cut := ⟨19853,[(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(0,2719696793371278),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f19853 : AnnotatedLeaf := [⟨⟨26684570948822072,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4384978780738208,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24684557300239930,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16303487008127724,[0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19853 : CornerProof.Search := .done
def c19879 : Cut := ⟨19879,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,10611356628042660),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-11839963420357035,-11301783264886261),(0,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f19879 : AnnotatedLeaf := [⟨⟨49942729460795235,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨518924636961583,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1056091014141837,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20539848926029279,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t19879 : CornerProof.Search := .done
def c19883 : Cut := ⟨19883,[(0,9432317002704587),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(0,4305441243766194)]⟩
def f19883 : AnnotatedLeaf := [⟨⟨21352135448644391,[0, 6, 3, 11, 8, 5, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨16257133566558737,[0, 9, 6, 10, 3, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2584356923212549,[0, 6, 10, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31863968099512257,[0, 6, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t19883 : CornerProof.Search := .done
def c19896 : Cut := ⟨19896,[(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f19896 : AnnotatedLeaf := [⟨⟨7754025244528274,[0, 9, 2, 7, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4405347224402336,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27023399420246706,[0, 6, 2, 7, 1, 8, 4, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨32874822148750618,[0, 9, 6, 2, 7, 10, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩]
def t19896 : CornerProof.Search := .done
def c19898 : Cut := ⟨19898,[(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f19898 : AnnotatedLeaf := [⟨⟨7754025244528274,[0, 9, 2, 7, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4405347224402336,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27023399420246706,[0, 6, 2, 7, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨32874822148750618,[0, 9, 6, 2, 7, 10, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩]
def t19898 : CornerProof.Search := .done
def c19911 : Cut := ⟨19911,[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,538180155470774)]⟩
def f19911 : AnnotatedLeaf := [⟨⟨16411010252783723,[0, 6, 2, 10, 1, 11, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨8820595090167889,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25930115086308657,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20895873608667665,[0, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t19911 : CornerProof.Search := .done
def c19921 : Cut := ⟨19921,[(74279496396298625,75458536021636699),(346637649849393573,353711887601422013),(0,10611356628042660),(16318180760227669,21757574346970226),(-7534522176590841,-6996342021120067),(16318180760227669,16998104958570488),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f19921 : AnnotatedLeaf := [⟨⟨9185922336138977,[0, 6, 2, 7, 3, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨16720201966868286,[0, 9, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4944504048502700,[0, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨41206965686417971,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t19921 : CornerProof.Search := .done
def c19925 : Cut := ⟨19925,[(9432317002704587,14148475504056880),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(12916323731298582,14246858558297638),(-19528823595889891,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-820016140727560),(2152720621883097,4305441243766194)]⟩
def f19925 : AnnotatedLeaf := [⟨⟨3341024206602417,[4, 0, 5, 1, 11]⟩,.terminal⟩,⟨⟨24685460157208668,[9, 5, 1, 11, 4, 7]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21747486860265668,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22283622813851181,[0, 2, 5, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t19925 : CornerProof.Search := .done
def c19928 : Cut := ⟨19928,[(9432317002704587,14148475504056880),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(8694844716681322,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f19928 : AnnotatedLeaf := [⟨⟨3341024206602417,[4, 0, 5, 1, 11]⟩,.terminal⟩,⟨⟨24685460157208668,[9, 5, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨21747486860265668,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨22283622813851181,[0, 2, 5, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t19928 : CornerProof.Search := .done
def c19945 : Cut := ⟨19945,[(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f19945 : AnnotatedLeaf := [⟨⟨3993738250471815,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35863020453429182,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27225030043134913,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4975805290892024,[0, 9, 5, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t19945 : CornerProof.Search := .done
def cuts : List Cut := [c19808,c19815,c19816,c19822,c19823,c19833,c19847,c19850,c19853,c19879,c19883,c19896,c19898,c19911,c19921,c19925,c19928,c19945]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19808,t19808,c19808.box),(f19815,t19815,c19815.box),(f19816,t19816,c19816.box),(f19822,t19822,c19822.box),(f19823,t19823,c19823.box),(f19833,t19833,c19833.box),(f19847,t19847,c19847.box),(f19850,t19850,c19850.box),(f19853,t19853,c19853.box),(f19879,t19879,c19879.box),(f19883,t19883,c19883.box),(f19896,t19896,c19896.box),(f19898,t19898,c19898.box),(f19911,t19911,c19911.box),(f19921,t19921,c19921.box),(f19925,t19925,c19925.box),(f19928,t19928,c19928.box),(f19945,t19945,c19945.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19808 : FifthStrict.CornerKernel.rawCheck f19808 t19808 c19808.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19808 : StrictCut c19808 := physical c19808 f19808 t19808 check19808
theorem check19815 : FifthStrict.CornerKernel.rawCheck f19815 t19815 c19815.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19815 : StrictCut c19815 := physical c19815 f19815 t19815 check19815
theorem check19816 : FifthStrict.CornerKernel.rawCheck f19816 t19816 c19816.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19816 : StrictCut c19816 := physical c19816 f19816 t19816 check19816
theorem check19822 : FifthStrict.CornerKernel.rawCheck f19822 t19822 c19822.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19822 : StrictCut c19822 := physical c19822 f19822 t19822 check19822
theorem check19823 : FifthStrict.CornerKernel.rawCheck f19823 t19823 c19823.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19823 : StrictCut c19823 := physical c19823 f19823 t19823 check19823
theorem check19833 : FifthStrict.CornerKernel.rawCheck f19833 t19833 c19833.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19833 : StrictCut c19833 := physical c19833 f19833 t19833 check19833
theorem check19847 : FifthStrict.CornerKernel.rawCheck f19847 t19847 c19847.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19847 : StrictCut c19847 := physical c19847 f19847 t19847 check19847
theorem check19850 : FifthStrict.CornerKernel.rawCheck f19850 t19850 c19850.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19850 : StrictCut c19850 := physical c19850 f19850 t19850 check19850
theorem check19853 : FifthStrict.CornerKernel.rawCheck f19853 t19853 c19853.box = true := check_of_batch batchCheckOK 8 rfl
theorem area19853 : StrictCut c19853 := physical c19853 f19853 t19853 check19853
theorem check19879 : FifthStrict.CornerKernel.rawCheck f19879 t19879 c19879.box = true := check_of_batch batchCheckOK 9 rfl
theorem area19879 : StrictCut c19879 := physical c19879 f19879 t19879 check19879
theorem check19883 : FifthStrict.CornerKernel.rawCheck f19883 t19883 c19883.box = true := check_of_batch batchCheckOK 10 rfl
theorem area19883 : StrictCut c19883 := physical c19883 f19883 t19883 check19883
theorem check19896 : FifthStrict.CornerKernel.rawCheck f19896 t19896 c19896.box = true := check_of_batch batchCheckOK 11 rfl
theorem area19896 : StrictCut c19896 := physical c19896 f19896 t19896 check19896
theorem check19898 : FifthStrict.CornerKernel.rawCheck f19898 t19898 c19898.box = true := check_of_batch batchCheckOK 12 rfl
theorem area19898 : StrictCut c19898 := physical c19898 f19898 t19898 check19898
theorem check19911 : FifthStrict.CornerKernel.rawCheck f19911 t19911 c19911.box = true := check_of_batch batchCheckOK 13 rfl
theorem area19911 : StrictCut c19911 := physical c19911 f19911 t19911 check19911
theorem check19921 : FifthStrict.CornerKernel.rawCheck f19921 t19921 c19921.box = true := check_of_batch batchCheckOK 14 rfl
theorem area19921 : StrictCut c19921 := physical c19921 f19921 t19921 check19921
theorem check19925 : FifthStrict.CornerKernel.rawCheck f19925 t19925 c19925.box = true := check_of_batch batchCheckOK 15 rfl
theorem area19925 : StrictCut c19925 := physical c19925 f19925 t19925 check19925
theorem check19928 : FifthStrict.CornerKernel.rawCheck f19928 t19928 c19928.box = true := check_of_batch batchCheckOK 16 rfl
theorem area19928 : StrictCut c19928 := physical c19928 f19928 t19928 check19928
theorem check19945 : FifthStrict.CornerKernel.rawCheck f19945 t19945 c19945.box = true := check_of_batch batchCheckOK 17 rfl
theorem area19945 : StrictCut c19945 := physical c19945 f19945 t19945 check19945
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19808
  · exact area19815
  · exact area19816
  · exact area19822
  · exact area19823
  · exact area19833
  · exact area19847
  · exact area19850
  · exact area19853
  · exact area19879
  · exact area19883
  · exact area19896
  · exact area19898
  · exact area19911
  · exact area19921
  · exact area19925
  · exact area19928
  · exact area19945
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0507
