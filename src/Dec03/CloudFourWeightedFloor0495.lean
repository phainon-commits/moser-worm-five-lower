import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0495
def c17894 : Cut := ⟨17894,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(4421398595017775,7074237752028440),(0,1359848396685639),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9687242798473938,-8610882487532389),(0,679924198342819),(-2690900777353873,-2152720621883098)]⟩
def f17894 : AnnotatedLeaf := [⟨⟨8503057665541854,[2, 7, 10, 1, 3, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21015690471630773,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24666194118290747,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17872651782464560,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17894 : CornerProof.Search := .done
def c17911 : Cut := ⟨17911,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(0,2719696793371278),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f17911 : AnnotatedLeaf := [⟨⟨24415132778526055,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14367497598408718,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20446386191336820,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12828577469656340,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t17911 : CornerProof.Search := .done
def c17913 : Cut := ⟨17913,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(0,2719696793371278),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f17913 : AnnotatedLeaf := [⟨⟨24415132778526055,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14367497598408718,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20446386191336820,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12828577469656340,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t17913 : CornerProof.Search := .done
def c17915 : Cut := ⟨17915,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(0,2719696793371278),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f17915 : AnnotatedLeaf := [⟨⟨24415132778526055,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14367497598408718,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20446386191336820,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12828577469656340,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t17915 : CornerProof.Search := .done
def c17918 : Cut := ⟨17918,[(73100456770960552,73689976583629588),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f17918 : AnnotatedLeaf := [⟨⟨8503057665541854,[2, 7, 10, 1, 3, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21015690471630773,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24666194118290747,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17872651782464560,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17918 : CornerProof.Search := .done
def c17919 : Cut := ⟨17919,[(73100456770960552,73689976583629588),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f17919 : AnnotatedLeaf := [⟨⟨8503057665541854,[2, 7, 10, 1, 3, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21015690471630773,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨24666194118290747,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17872651782464560,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17919 : CornerProof.Search := .done
def c17920 : Cut := ⟨17920,[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,-310442129513903)]⟩
def f17920 : AnnotatedLeaf := [⟨⟨8503057665541854,[2, 7, 10, 1, 3, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21015690471630773,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨24666194118290747,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,.terminal⟩,⟨⟨17872651782464560,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t17920 : CornerProof.Search := .done
def c17923 : Cut := ⟨17923,[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f17923 : AnnotatedLeaf := [⟨⟨8503057665541854,[2, 7, 10, 1, 3, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21015690471630773,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨24666194118290747,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17872651782464560,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t17923 : CornerProof.Search := .done
def c17924 : Cut := ⟨17924,[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f17924 : AnnotatedLeaf := [⟨⟨8503057665541854,[2, 7, 10, 1, 3, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21015690471630773,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨24666194118290747,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17872651782464560,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17924 : CornerProof.Search := .done
def c17942 : Cut := ⟨17942,[(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-14375589450046396,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f17942 : AnnotatedLeaf := [⟨⟨16926766445277864,[4, 0, 5, 6, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8939423322940797,[4, 9, 5, 1, 11]⟩,.terminal⟩,⟨⟨10728192062150208,[5, 10, 1, 11, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨35463212207559065,[4, 9, 5, 10, 1, 7]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t17942 : CornerProof.Search := .done
def c17998 : Cut := ⟨17998,[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-14473439339294260,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-198727638597201)]⟩
def f17998 : AnnotatedLeaf := [⟨⟨14392537900567274,[5, 1, 11, 7, 12, 4, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6103645276396525,[5, 10, 1, 7, 12, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17328206435364970,[5, 2, 10, 1, 7, 12, 4, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨34233204425599165,[4, 0, 9, 5, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t17998 : CornerProof.Search := .done
def c18001 : Cut := ⟨18001,[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f18001 : AnnotatedLeaf := [⟨⟨14392537900567274,[5, 1, 11, 7, 12, 4, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6103645276396525,[5, 10, 1, 7, 12, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17328206435364970,[5, 2, 10, 1, 7, 12, 4, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨34233204425599165,[4, 0, 9, 5, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t18001 : CornerProof.Search := .done
def c18024 : Cut := ⟨18024,[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]⟩
def f18024 : AnnotatedLeaf := [⟨⟨13098072655185409,[2, 8, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18414029277497985,[2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19317758544271891,[2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21227733560972649,[2, 8, 5, 1, 11, 6, 4, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t18024 : CornerProof.Search := .done
def c18042 : Cut := ⟨18042,[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f18042 : AnnotatedLeaf := [⟨⟨26172027175128732,[4, 0, 9, 8, 5, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1894571334986293,[0, 9, 2, 5, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨31526929192281650,[0, 9, 2, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12464066335531259,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t18042 : CornerProof.Search := .done
def c18064 : Cut := ⟨18064,[(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f18064 : AnnotatedLeaf := [⟨⟨2529529092542624,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12968749810301629,[0, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨18463627816510984,[2, 10, 3, 7, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨38095687318572697,[0, 2, 10, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t18064 : CornerProof.Search := .done
def c18068 : Cut := ⟨18068,[(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f18068 : AnnotatedLeaf := [⟨⟨20978568828162061,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14834693731100442,[0, 9, 2, 10, 3, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨14987018080424744,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21257313398240687,[0, 9, 2, 10, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩]
def t18068 : CornerProof.Search := .done
def c18097 : Cut := ⟨18097,[(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f18097 : AnnotatedLeaf := [⟨⟨22602351976422658,[7, 9, 8, 5, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨30671494222924092,[7, 12, 0, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6386775697885833,[7, 12, 0, 2, 3, 1, 11, 6, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨12396972140695352,[9, 2, 3, 10, 1, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩]
def t18097 : CornerProof.Search := .done
def c18103 : Cut := ⟨18103,[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(7534522176590839,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f18103 : AnnotatedLeaf := [⟨⟨22602351976422658,[7, 9, 8, 5, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨30671494222924092,[7, 12, 0, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6386775697885833,[7, 12, 0, 2, 3, 1, 11, 6, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨12396972140695352,[9, 2, 3, 10, 1, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩]
def t18103 : CornerProof.Search := .done
def cuts : List Cut := [c17894,c17911,c17913,c17915,c17918,c17919,c17920,c17923,c17924,c17942,c17998,c18001,c18024,c18042,c18064,c18068,c18097,c18103]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17894,t17894,c17894.box),(f17911,t17911,c17911.box),(f17913,t17913,c17913.box),(f17915,t17915,c17915.box),(f17918,t17918,c17918.box),(f17919,t17919,c17919.box),(f17920,t17920,c17920.box),(f17923,t17923,c17923.box),(f17924,t17924,c17924.box),(f17942,t17942,c17942.box),(f17998,t17998,c17998.box),(f18001,t18001,c18001.box),(f18024,t18024,c18024.box),(f18042,t18042,c18042.box),(f18064,t18064,c18064.box),(f18068,t18068,c18068.box),(f18097,t18097,c18097.box),(f18103,t18103,c18103.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17894 : FifthStrict.CornerKernel.rawCheck f17894 t17894 c17894.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17894 : StrictCut c17894 := physical c17894 f17894 t17894 check17894
theorem check17911 : FifthStrict.CornerKernel.rawCheck f17911 t17911 c17911.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17911 : StrictCut c17911 := physical c17911 f17911 t17911 check17911
theorem check17913 : FifthStrict.CornerKernel.rawCheck f17913 t17913 c17913.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17913 : StrictCut c17913 := physical c17913 f17913 t17913 check17913
theorem check17915 : FifthStrict.CornerKernel.rawCheck f17915 t17915 c17915.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17915 : StrictCut c17915 := physical c17915 f17915 t17915 check17915
theorem check17918 : FifthStrict.CornerKernel.rawCheck f17918 t17918 c17918.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17918 : StrictCut c17918 := physical c17918 f17918 t17918 check17918
theorem check17919 : FifthStrict.CornerKernel.rawCheck f17919 t17919 c17919.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17919 : StrictCut c17919 := physical c17919 f17919 t17919 check17919
theorem check17920 : FifthStrict.CornerKernel.rawCheck f17920 t17920 c17920.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17920 : StrictCut c17920 := physical c17920 f17920 t17920 check17920
theorem check17923 : FifthStrict.CornerKernel.rawCheck f17923 t17923 c17923.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17923 : StrictCut c17923 := physical c17923 f17923 t17923 check17923
theorem check17924 : FifthStrict.CornerKernel.rawCheck f17924 t17924 c17924.box = true := check_of_batch batchCheckOK 8 rfl
theorem area17924 : StrictCut c17924 := physical c17924 f17924 t17924 check17924
theorem check17942 : FifthStrict.CornerKernel.rawCheck f17942 t17942 c17942.box = true := check_of_batch batchCheckOK 9 rfl
theorem area17942 : StrictCut c17942 := physical c17942 f17942 t17942 check17942
theorem check17998 : FifthStrict.CornerKernel.rawCheck f17998 t17998 c17998.box = true := check_of_batch batchCheckOK 10 rfl
theorem area17998 : StrictCut c17998 := physical c17998 f17998 t17998 check17998
theorem check18001 : FifthStrict.CornerKernel.rawCheck f18001 t18001 c18001.box = true := check_of_batch batchCheckOK 11 rfl
theorem area18001 : StrictCut c18001 := physical c18001 f18001 t18001 check18001
theorem check18024 : FifthStrict.CornerKernel.rawCheck f18024 t18024 c18024.box = true := check_of_batch batchCheckOK 12 rfl
theorem area18024 : StrictCut c18024 := physical c18024 f18024 t18024 check18024
theorem check18042 : FifthStrict.CornerKernel.rawCheck f18042 t18042 c18042.box = true := check_of_batch batchCheckOK 13 rfl
theorem area18042 : StrictCut c18042 := physical c18042 f18042 t18042 check18042
theorem check18064 : FifthStrict.CornerKernel.rawCheck f18064 t18064 c18064.box = true := check_of_batch batchCheckOK 14 rfl
theorem area18064 : StrictCut c18064 := physical c18064 f18064 t18064 check18064
theorem check18068 : FifthStrict.CornerKernel.rawCheck f18068 t18068 c18068.box = true := check_of_batch batchCheckOK 15 rfl
theorem area18068 : StrictCut c18068 := physical c18068 f18068 t18068 check18068
theorem check18097 : FifthStrict.CornerKernel.rawCheck f18097 t18097 c18097.box = true := check_of_batch batchCheckOK 16 rfl
theorem area18097 : StrictCut c18097 := physical c18097 f18097 t18097 check18097
theorem check18103 : FifthStrict.CornerKernel.rawCheck f18103 t18103 c18103.box = true := check_of_batch batchCheckOK 17 rfl
theorem area18103 : StrictCut c18103 := physical c18103 f18103 t18103 check18103
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17894
  · exact area17911
  · exact area17913
  · exact area17915
  · exact area17918
  · exact area17919
  · exact area17920
  · exact area17923
  · exact area17924
  · exact area17942
  · exact area17998
  · exact area18001
  · exact area18024
  · exact area18042
  · exact area18064
  · exact area18068
  · exact area18097
  · exact area18103
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0495
