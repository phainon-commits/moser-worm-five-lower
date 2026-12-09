import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0641
def c16748 : Cut := ⟨16748,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f16748 : AnnotatedLeaf := [⟨⟨2310745952027222,[2, 1, 11, 12, 0, 6]⟩,.terminal⟩,⟨⟨785451770192229,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨37772581066906628,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨27156151197800374,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4032664051001480,[6, 2, 7, 1, 12, 0]⟩,.terminal⟩]
def t16748 : CornerProof.Search := .done
def c16751 : Cut := ⟨16751,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f16751 : AnnotatedLeaf := [⟨⟨1311305897742063,[0, 6, 2, 10, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3460545705487564,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨20929160181887921,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19449106279605730,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26907475973204655,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩]
def t16751 : CornerProof.Search := .done
def c16754 : Cut := ⟨16754,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f16754 : AnnotatedLeaf := [⟨⟨543158614642854,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨33398678983908909,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨520573026482794,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15578961142370175,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22016222270523201,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩]
def t16754 : CornerProof.Search := .done
def c16766 : Cut := ⟨16766,[(70152857707615368,70447617613949886),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f16766 : AnnotatedLeaf := [⟨⟨543158614642854,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨33398678983908909,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨520573026482794,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15578961142370175,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22016222270523201,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩]
def t16766 : CornerProof.Search := .done
def c16773 : Cut := ⟨16773,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f16773 : AnnotatedLeaf := [⟨⟨973447870335914,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10294258338255786,[2, 7, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6624718015669255,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6497031094470605,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨47668138719196374,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t16773 : CornerProof.Search := .done
def c16785 : Cut := ⟨16785,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f16785 : AnnotatedLeaf := [⟨⟨9023703542252221,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨13298056906165038,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3833303242325467,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨28077118658680785,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17825411688504423,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.rotate 4 .terminal)⟩]
def t16785 : CornerProof.Search := .done
def c16794 : Cut := ⟨16794,[(70742377520284405,73100456770960552),(345532300200639129,345753370130390018),(3537118876014220,5305678314021330),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-9956332876209325,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f16794 : AnnotatedLeaf := [⟨⟨10535518846719261,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨13024496447353131,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨32320469386873972,[6, 2, 7, 1, 5, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨1730936034810510,[2, 7, 10, 1, 3, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14446173322171059,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.rotate 3 .terminal)⟩]
def t16794 : CornerProof.Search := .done
def c16796 : Cut := ⟨16796,[(71626657239287959,71921417145622478),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12238635570170754,-11558711371827934),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f16796 : AnnotatedLeaf := [⟨⟨973447870335914,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨10294258338255786,[2, 7, 1, 8, 12, 0, 9, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨6624718015669255,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨6497031094470605,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨47668138719196374,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 2 .terminal)⟩]
def t16796 : CornerProof.Search := .done
def c16827 : Cut := ⟨16827,[(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f16827 : AnnotatedLeaf := [⟨⟨12911491476984805,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨3428370908885719,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5947363019452177,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22515252670462040,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal)))⟩,⟨⟨27255115962143193,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t16827 : CornerProof.Search := .done
def c16850 : Cut := ⟨16850,[(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(0,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-4305441243766195,-1076360310941549)]⟩
def f16850 : AnnotatedLeaf := [⟨⟨5063534979287637,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33901770838078103,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12151173179420223,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨19358593726928373,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1582521314213599,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t16850 : CornerProof.Search := .done
def c16901 : Cut := ⟨16901,[(68384298269608258,70742377520284405),(342658391113877575,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-3399620991714099),(-7803612254326228,-7534522176590841),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f16901 : AnnotatedLeaf := [⟨⟨9086100149398601,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20688529086114097,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14548571256033244,[0, 6, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4169875973283438,[0, 9, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23564517573098554,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal)))⟩]
def t16901 : CornerProof.Search := .done
def c16902 : Cut := ⟨16902,[(68384298269608258,70742377520284405),(342658391113877575,343100530973379353),(3537118876014220,7074237752028440),(-3399620991714099,-2719696793371279),(-7803612254326228,-7534522176590841),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f16902 : AnnotatedLeaf := [⟨⟨9086100149398601,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20688529086114097,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14548571256033244,[0, 6, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4169875973283438,[0, 9, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23564517573098554,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal)))⟩]
def t16902 : CornerProof.Search := .done
def c16926 : Cut := ⟨16926,[(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f16926 : AnnotatedLeaf := [⟨⟨17643730642871180,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7496873164569933,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7673053621704696,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25147800991991216,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14096135616790909,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t16926 : CornerProof.Search := .done
def c16931 : Cut := ⟨16931,[(66026219018932111,70742377520284405),(346637649849393573,348406209287400683),(0,14148475504056880),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f16931 : AnnotatedLeaf := [⟨⟨59621390055704,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨67014283031213,[0, 6, 2, 7, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨34456306770358794,[0, 6, 2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨32960159020621014,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨4514492573861209,[0, 6, 2, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t16931 : CornerProof.Search := .done
def c16942 : Cut := ⟨16942,[(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12812994582600075),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]⟩
def f16942 : AnnotatedLeaf := [⟨⟨1832767322301751,[4, 8, 2, 5, 10, 1]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨31552128268846801,[7, 0, 2, 5, 10, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨7260512582795295,[9, 5, 1, 4, 12]⟩,.terminal⟩,⟨⟨11275594364678739,[7, 12, 2, 5, 1, 6]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨20136591499305348,[4, 8, 2, 5, 1, 11]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t16942 : CornerProof.Search := .done
def c16961 : Cut := ⟨16961,[(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f16961 : AnnotatedLeaf := [⟨⟨24462458501370368,[9, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨3690987696351696,[9, 2, 10, 1, 7, 12]⟩,.terminal⟩,⟨⟨12117827747263465,[0, 8, 5, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13068504266886013,[0, 8, 2, 10, 1, 7, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18717815826056391,[9, 5, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t16961 : CornerProof.Search := .done
def c16962 : Cut := ⟨16962,[(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f16962 : AnnotatedLeaf := [⟨⟨26554676372302625,[9, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨9234000387860182,[9, 2, 10, 1, 7, 12]⟩,.terminal⟩,⟨⟨5103829946161616,[9, 2, 1, 3, 7, 12]⟩,.terminal⟩,⟨⟨10699503267832730,[9, 5, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20465584063770781,[0, 8, 5, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩]
def t16962 : CornerProof.Search := .done
def c16974 : Cut := ⟨16974,[(58951981266903670,61310060517579817),(77816615272312842,84890853024341283),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-7999413273741578,-4305441243766195),(-3399620991714099,-2719696793371279),(-2152720621883098,0)]⟩
def f16974 : AnnotatedLeaf := [⟨⟨26554676372302625,[9, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨9234000387860182,[9, 2, 10, 1, 7, 12]⟩,.terminal⟩,⟨⟨5103829946161616,[9, 2, 1, 3, 7, 12]⟩,.terminal⟩,⟨⟨10699503267832730,[9, 5, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20465584063770781,[0, 8, 5, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t16974 : CornerProof.Search := .done
def cuts : List Cut := [c16748,c16751,c16754,c16766,c16773,c16785,c16794,c16796,c16827,c16850,c16901,c16902,c16926,c16931,c16942,c16961,c16962,c16974]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16748,t16748,c16748.box),(f16751,t16751,c16751.box),(f16754,t16754,c16754.box),(f16766,t16766,c16766.box),(f16773,t16773,c16773.box),(f16785,t16785,c16785.box),(f16794,t16794,c16794.box),(f16796,t16796,c16796.box),(f16827,t16827,c16827.box),(f16850,t16850,c16850.box),(f16901,t16901,c16901.box),(f16902,t16902,c16902.box),(f16926,t16926,c16926.box),(f16931,t16931,c16931.box),(f16942,t16942,c16942.box),(f16961,t16961,c16961.box),(f16962,t16962,c16962.box),(f16974,t16974,c16974.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16748 : FifthStrict.CornerKernel.rawCheck f16748 t16748 c16748.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16748 : StrictCut c16748 := physical c16748 f16748 t16748 check16748
theorem check16751 : FifthStrict.CornerKernel.rawCheck f16751 t16751 c16751.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16751 : StrictCut c16751 := physical c16751 f16751 t16751 check16751
theorem check16754 : FifthStrict.CornerKernel.rawCheck f16754 t16754 c16754.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16754 : StrictCut c16754 := physical c16754 f16754 t16754 check16754
theorem check16766 : FifthStrict.CornerKernel.rawCheck f16766 t16766 c16766.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16766 : StrictCut c16766 := physical c16766 f16766 t16766 check16766
theorem check16773 : FifthStrict.CornerKernel.rawCheck f16773 t16773 c16773.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16773 : StrictCut c16773 := physical c16773 f16773 t16773 check16773
theorem check16785 : FifthStrict.CornerKernel.rawCheck f16785 t16785 c16785.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16785 : StrictCut c16785 := physical c16785 f16785 t16785 check16785
theorem check16794 : FifthStrict.CornerKernel.rawCheck f16794 t16794 c16794.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16794 : StrictCut c16794 := physical c16794 f16794 t16794 check16794
theorem check16796 : FifthStrict.CornerKernel.rawCheck f16796 t16796 c16796.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16796 : StrictCut c16796 := physical c16796 f16796 t16796 check16796
theorem check16827 : FifthStrict.CornerKernel.rawCheck f16827 t16827 c16827.box = true := check_of_batch batchCheckOK 8 rfl
theorem area16827 : StrictCut c16827 := physical c16827 f16827 t16827 check16827
theorem check16850 : FifthStrict.CornerKernel.rawCheck f16850 t16850 c16850.box = true := check_of_batch batchCheckOK 9 rfl
theorem area16850 : StrictCut c16850 := physical c16850 f16850 t16850 check16850
theorem check16901 : FifthStrict.CornerKernel.rawCheck f16901 t16901 c16901.box = true := check_of_batch batchCheckOK 10 rfl
theorem area16901 : StrictCut c16901 := physical c16901 f16901 t16901 check16901
theorem check16902 : FifthStrict.CornerKernel.rawCheck f16902 t16902 c16902.box = true := check_of_batch batchCheckOK 11 rfl
theorem area16902 : StrictCut c16902 := physical c16902 f16902 t16902 check16902
theorem check16926 : FifthStrict.CornerKernel.rawCheck f16926 t16926 c16926.box = true := check_of_batch batchCheckOK 12 rfl
theorem area16926 : StrictCut c16926 := physical c16926 f16926 t16926 check16926
theorem check16931 : FifthStrict.CornerKernel.rawCheck f16931 t16931 c16931.box = true := check_of_batch batchCheckOK 13 rfl
theorem area16931 : StrictCut c16931 := physical c16931 f16931 t16931 check16931
theorem check16942 : FifthStrict.CornerKernel.rawCheck f16942 t16942 c16942.box = true := check_of_batch batchCheckOK 14 rfl
theorem area16942 : StrictCut c16942 := physical c16942 f16942 t16942 check16942
theorem check16961 : FifthStrict.CornerKernel.rawCheck f16961 t16961 c16961.box = true := check_of_batch batchCheckOK 15 rfl
theorem area16961 : StrictCut c16961 := physical c16961 f16961 t16961 check16961
theorem check16962 : FifthStrict.CornerKernel.rawCheck f16962 t16962 c16962.box = true := check_of_batch batchCheckOK 16 rfl
theorem area16962 : StrictCut c16962 := physical c16962 f16962 t16962 check16962
theorem check16974 : FifthStrict.CornerKernel.rawCheck f16974 t16974 c16974.box = true := check_of_batch batchCheckOK 17 rfl
theorem area16974 : StrictCut c16974 := physical c16974 f16974 t16974 check16974
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16748
  · exact area16751
  · exact area16754
  · exact area16766
  · exact area16773
  · exact area16785
  · exact area16794
  · exact area16796
  · exact area16827
  · exact area16850
  · exact area16901
  · exact area16902
  · exact area16926
  · exact area16931
  · exact area16942
  · exact area16961
  · exact area16962
  · exact area16974
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0641
