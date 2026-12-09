import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0664
def c26252 : Cut := ⟨26252,[(73100456770960552,75458536021636699),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f26252 : AnnotatedLeaf := [⟨⟨4041186730952723,[0, 9, 5, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨242851241372346,[0, 5, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16630322495581823,[0, 9, 8, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨35746934480765641,[0, 9, 5, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15396299089255400,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t26252 : CornerProof.Search := .done
def c26277 : Cut := ⟨26277,[(58951981266903670,61310060517579817),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f26277 : AnnotatedLeaf := [⟨⟨10726911249143095,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25735730168467070,[0, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9508149494665933,[0, 9, 2, 3, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4293859070682366,[0, 9, 8, 2, 10, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21792944054969469,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t26277 : CornerProof.Search := .done
def c26283 : Cut := ⟨26283,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-6189071787913905),(1359848396685639,2719696793371278),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f26283 : AnnotatedLeaf := [⟨⟨16754032231389591,[0, 8, 5, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12668698326459099,[0, 9, 2, 10, 1, 3, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3038340088931354,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14686698559337412,[0, 9, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24909824831810478,[0, 9, 8, 2, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26283 : CornerProof.Search := .done
def c26287 : Cut := ⟨26287,[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f26287 : AnnotatedLeaf := [⟨⟨6584930838700248,[0, 9, 2, 5, 1, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩,⟨⟨7419684053610504,[0, 5, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨21456383238152905,[0, 9, 2, 5, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9162175026285663,[0, 9, 2, 5, 10, 1, 3, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27434420881178614,[0, 2, 5, 10, 1, 11, 7, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩]
def t26287 : CornerProof.Search := .done
def c26288 : Cut := ⟨26288,[(61310060517579817,63668139768255964),(148558992792597245,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-13598483966856393),(-16068333302692142,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]⟩
def f26288 : AnnotatedLeaf := [⟨⟨19117325177425949,[4, 7, 2, 10, 1, 11, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18856380129571694,[4, 8, 5, 10, 1, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9840376580744768,[4, 9, 8, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19744458992211798,[2, 5, 10, 1, 11, 6, 4, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4499053157973726,[4, 7, 8, 5, 10, 1, 11]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t26288 : CornerProof.Search := .done
def c26297 : Cut := ⟨26297,[(62489100142917890,63668139768255964),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f26297 : AnnotatedLeaf := [⟨⟨6181765868454398,[5, 10, 1, 3, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22879164200883065,[5, 10, 1, 3, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14810655764909647,[0, 9, 8, 5, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨17131633895290255,[0, 9, 2, 10, 1, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨11054374308390568,[0, 9, 8, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26297 : CornerProof.Search := .done
def c26338 : Cut := ⟨26338,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,14148475504056880),(-16318180760227671,-15638256561884852),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f26338 : AnnotatedLeaf := [⟨⟨1205010426127390,[4, 7, 0, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨38003302925775016,[4, 7, 12, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4783889328716822,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7519856006245924,[9, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20545535351062782,[9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t26338 : CornerProof.Search := .done
def c26348 : Cut := ⟨26348,[(14148475504056880,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(4305441243766194,6651637226217069),(-21757574346970227,-16318180760227671),(1515372643769505,4305441243766194),(-8159090380113836,-5439393586742557),(0,2152720621883097)]⟩
def f26348 : AnnotatedLeaf := [⟨⟨17746299439837400,[2, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1326048521194253,[2, 8, 1, 11, 6, 4, 0]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨13645203012354040,[2, 5, 10, 1, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16975652478801015,[9, 8, 10, 1, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22364390585741225,[2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def t26348 : CornerProof.Search := .done
def c26392 : Cut := ⟨26392,[(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f26392 : AnnotatedLeaf := [⟨⟨767265585611295,[4, 0, 9, 2, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨17815708178902786,[0, 9, 2, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10947959930797772,[0, 9, 2, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15877586459102618,[0, 2, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨26649073883513464,[0, 9, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t26392 : CornerProof.Search := .done
def c26399 : Cut := ⟨26399,[(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(7074237752028440,8842797190035550),(-16318180760227671,-10878787173485114),(12916323731298582,13992684042240130),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f26399 : AnnotatedLeaf := [⟨⟨5769209126758706,[0, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11506146683534502,[9, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12575660371190456,[9, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13295114952010772,[0, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28911462904433498,[0, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t26399 : CornerProof.Search := .done
def c26436 : Cut := ⟨26436,[(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,14148475504056880),(0,5439393586742556),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
def f26436 : AnnotatedLeaf := [⟨⟨13615750695770136,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13195643321256376,[0, 2, 5, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4303543030566453,[0, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨21043438409942898,[0, 9, 8, 5, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19899218580392072,[0, 8, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t26436 : CornerProof.Search := .done
def c26444 : Cut := ⟨26444,[(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(2719696793371278,8159090380113834),(6458161865649291,8610882487532388),(-1359848396685640,-679924198342820),(2152720621883097,3229080932824645)]⟩
def f26444 : AnnotatedLeaf := [⟨⟨18207732853338228,[12, 0, 8, 10, 1, 6, 4]⟩,.terminal⟩,⟨⟨15156973713170371,[0, 8, 5, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9825944659797693,[0, 8, 10, 3, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17382554290401009,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨11484388521220633,[0, 2, 10, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t26444 : CornerProof.Search := .done
def c26445 : Cut := ⟨26445,[(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(2719696793371278,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]⟩
def f26445 : AnnotatedLeaf := [⟨⟨20153957687852823,[0, 9, 8, 5, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1127586343901074,[4, 12, 0, 9, 8, 5, 1, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨18353866681207329,[0, 9, 2, 1, 6, 4, 7, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨12742342268503416,[8, 10, 1, 6, 4, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19679841056463292,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩]
def t26445 : CornerProof.Search := .done
def c26468 : Cut := ⟨26468,[(56593902016227524,58951981266903670),(205152894808824767,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]⟩
def f26468 : AnnotatedLeaf := [⟨⟨17629141213863915,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7900853617192440,[0, 7, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35632053166395501,[2, 10, 1, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5548463636015660,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5347082404460418,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t26468 : CornerProof.Search := .done
def c26477 : Cut := ⟨26477,[(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,10611356628042660),(12238635570170752,13598483966856391),(6996342021120065,7534522176590839),(6799241983428195,8159090380113834),(8610882487532388,9149062643003162),(0,4079545190056917),(0,4305441243766194)]⟩
def f26477 : AnnotatedLeaf := [⟨⟨3213748013562097,[0, 9, 8, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 4 9 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18188376958600542,[0, 8, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 0 3 true (.side 8 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨16612778145388572,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨27045514760548074,[0, 9, 8, 5, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6997176159828648,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t26477 : CornerProof.Search := .done
def c26482 : Cut := ⟨26482,[(2358079250676146,4716158501352293),(120262041784483484,141484755040568805),(0,14148475504056880),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,10878787173485113),(-4305441243766195,0)]⟩
def f26482 : AnnotatedLeaf := [⟨⟨958083606993406,[0, 9, 2, 3, 1, 4, 7]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨277740736014828,[2, 3, 11, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨39377754478439585,[2, 3, 1, 6, 4, 0]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11530760537345395,[0, 8, 5, 3, 1, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19913254679134720,[0, 8, 3, 1, 4, 7]⟩,(.rotate 3 .terminal)⟩]
def t26482 : CornerProof.Search := .done
def c26487 : Cut := ⟨26487,[(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(4305441243766194,6458161865649291),(2719696793371278,8159090380113834),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]⟩
def f26487 : AnnotatedLeaf := [⟨⟨19420451404994592,[0, 9, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨3255551430854115,[0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23908185819167647,[0, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9242742477983715,[0, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨16230662904927865,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def t26487 : CornerProof.Search := .done
def c26491 : Cut := ⟨26491,[(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(13992684042240130,15069044353181679),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]⟩
def f26491 : AnnotatedLeaf := [⟨⟨17865188255181706,[0, 9, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20774888094869561,[0, 9, 8, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4872291093419735,[0, 8, 5, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨20270238067791542,[0, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8274988526665390,[0, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t26491 : CornerProof.Search := .done
def cuts : List Cut := [c26252,c26277,c26283,c26287,c26288,c26297,c26338,c26348,c26392,c26399,c26436,c26444,c26445,c26468,c26477,c26482,c26487,c26491]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26252,t26252,c26252.box),(f26277,t26277,c26277.box),(f26283,t26283,c26283.box),(f26287,t26287,c26287.box),(f26288,t26288,c26288.box),(f26297,t26297,c26297.box),(f26338,t26338,c26338.box),(f26348,t26348,c26348.box),(f26392,t26392,c26392.box),(f26399,t26399,c26399.box),(f26436,t26436,c26436.box),(f26444,t26444,c26444.box),(f26445,t26445,c26445.box),(f26468,t26468,c26468.box),(f26477,t26477,c26477.box),(f26482,t26482,c26482.box),(f26487,t26487,c26487.box),(f26491,t26491,c26491.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26252 : FifthStrict.CornerKernel.rawCheck f26252 t26252 c26252.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26252 : StrictCut c26252 := physical c26252 f26252 t26252 check26252
theorem check26277 : FifthStrict.CornerKernel.rawCheck f26277 t26277 c26277.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26277 : StrictCut c26277 := physical c26277 f26277 t26277 check26277
theorem check26283 : FifthStrict.CornerKernel.rawCheck f26283 t26283 c26283.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26283 : StrictCut c26283 := physical c26283 f26283 t26283 check26283
theorem check26287 : FifthStrict.CornerKernel.rawCheck f26287 t26287 c26287.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26287 : StrictCut c26287 := physical c26287 f26287 t26287 check26287
theorem check26288 : FifthStrict.CornerKernel.rawCheck f26288 t26288 c26288.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26288 : StrictCut c26288 := physical c26288 f26288 t26288 check26288
theorem check26297 : FifthStrict.CornerKernel.rawCheck f26297 t26297 c26297.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26297 : StrictCut c26297 := physical c26297 f26297 t26297 check26297
theorem check26338 : FifthStrict.CornerKernel.rawCheck f26338 t26338 c26338.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26338 : StrictCut c26338 := physical c26338 f26338 t26338 check26338
theorem check26348 : FifthStrict.CornerKernel.rawCheck f26348 t26348 c26348.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26348 : StrictCut c26348 := physical c26348 f26348 t26348 check26348
theorem check26392 : FifthStrict.CornerKernel.rawCheck f26392 t26392 c26392.box = true := check_of_batch batchCheckOK 8 rfl
theorem area26392 : StrictCut c26392 := physical c26392 f26392 t26392 check26392
theorem check26399 : FifthStrict.CornerKernel.rawCheck f26399 t26399 c26399.box = true := check_of_batch batchCheckOK 9 rfl
theorem area26399 : StrictCut c26399 := physical c26399 f26399 t26399 check26399
theorem check26436 : FifthStrict.CornerKernel.rawCheck f26436 t26436 c26436.box = true := check_of_batch batchCheckOK 10 rfl
theorem area26436 : StrictCut c26436 := physical c26436 f26436 t26436 check26436
theorem check26444 : FifthStrict.CornerKernel.rawCheck f26444 t26444 c26444.box = true := check_of_batch batchCheckOK 11 rfl
theorem area26444 : StrictCut c26444 := physical c26444 f26444 t26444 check26444
theorem check26445 : FifthStrict.CornerKernel.rawCheck f26445 t26445 c26445.box = true := check_of_batch batchCheckOK 12 rfl
theorem area26445 : StrictCut c26445 := physical c26445 f26445 t26445 check26445
theorem check26468 : FifthStrict.CornerKernel.rawCheck f26468 t26468 c26468.box = true := check_of_batch batchCheckOK 13 rfl
theorem area26468 : StrictCut c26468 := physical c26468 f26468 t26468 check26468
theorem check26477 : FifthStrict.CornerKernel.rawCheck f26477 t26477 c26477.box = true := check_of_batch batchCheckOK 14 rfl
theorem area26477 : StrictCut c26477 := physical c26477 f26477 t26477 check26477
theorem check26482 : FifthStrict.CornerKernel.rawCheck f26482 t26482 c26482.box = true := check_of_batch batchCheckOK 15 rfl
theorem area26482 : StrictCut c26482 := physical c26482 f26482 t26482 check26482
theorem check26487 : FifthStrict.CornerKernel.rawCheck f26487 t26487 c26487.box = true := check_of_batch batchCheckOK 16 rfl
theorem area26487 : StrictCut c26487 := physical c26487 f26487 t26487 check26487
theorem check26491 : FifthStrict.CornerKernel.rawCheck f26491 t26491 c26491.box = true := check_of_batch batchCheckOK 17 rfl
theorem area26491 : StrictCut c26491 := physical c26491 f26491 t26491 check26491
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26252
  · exact area26277
  · exact area26283
  · exact area26287
  · exact area26288
  · exact area26297
  · exact area26338
  · exact area26348
  · exact area26392
  · exact area26399
  · exact area26436
  · exact area26444
  · exact area26445
  · exact area26468
  · exact area26477
  · exact area26482
  · exact area26487
  · exact area26491
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0664
