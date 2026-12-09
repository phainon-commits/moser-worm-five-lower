import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0543
def c29287 : Cut := ⟨29287,[(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(3537118876014220,10611356628042660),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]⟩
def f29287 : AnnotatedLeaf := [⟨⟨13953326414502723,[0, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 4 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨28889712391708993,[0, 9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6744664523613420,[0, 8, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨22469890708102799,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t29287 : CornerProof.Search := .done
def c29292 : Cut := ⟨29292,[(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f29292 : AnnotatedLeaf := [⟨⟨6024416948969924,[0, 9, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19784535408443137,[7, 0, 9, 5, 10, 1, 4]⟩,.terminal⟩,⟨⟨29599860518077222,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16648781162437652,[0, 8, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t29292 : CornerProof.Search := .done
def c29296 : Cut := ⟨29296,[(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]⟩
def f29296 : AnnotatedLeaf := [⟨⟨2408969459900173,[0, 9, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20194937974349739,[4, 0, 9, 8, 5, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨38236807865097931,[9, 2, 10, 1, 4, 7, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11216878738580091,[0, 9, 2, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t29296 : CornerProof.Search := .done
def c29305 : Cut := ⟨29305,[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]⟩
def f29305 : AnnotatedLeaf := [⟨⟨28773304256399730,[0, 9, 8, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5914142523045653,[0, 9, 8, 3, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨16568659658459752,[0, 9, 2, 10, 1, 6, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20801487600022798,[0, 9, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t29305 : CornerProof.Search := .done
def c29311 : Cut := ⟨29311,[(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(0,14148475504056880),(0,5439393586742556),(8610882487532388,9687242798473936),(-5439393586742557,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f29311 : AnnotatedLeaf := [⟨⟨4760074077714504,[0, 8, 5, 1, 4, 7]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11285079233724357,[0, 2, 5, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32612962330000997,[0, 8, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨23399478396488076,[0, 8, 5, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t29311 : CornerProof.Search := .done
def c29321 : Cut := ⟨29321,[(0,2358079250676146),(120262041784483484,134410517288540364),(0,7074237752028440),(0,2719696793371278),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,5381801554707742)]⟩
def f29321 : AnnotatedLeaf := [⟨⟨37832218453748209,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6054436136621707,[0, 2, 3, 10, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨4846791212798696,[12, 0, 8, 3, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨23324148234759321,[12, 0, 8, 5, 1, 11, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t29321 : CornerProof.Search := .done
def c29324 : Cut := ⟨29324,[(0,4716158501352293),(120262041784483484,134410517288540364),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(2719696793371278,8159090380113834),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,4305441243766194)]⟩
def f29324 : AnnotatedLeaf := [⟨⟨21722518543643556,[9, 2, 10, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨27946564133342115,[0, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨6559937596735529,[9, 8, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15828573764206734,[9, 8, 5, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t29324 : CornerProof.Search := .done
def c29325 : Cut := ⟨29325,[(0,4716158501352293),(120262041784483484,134410517288540364),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(8610882487532388,11915391868644057),(0,8159090380113834),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f29325 : AnnotatedLeaf := [⟨⟨15532628902037322,[9, 1, 6, 4, 7, 12, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22348166602270804,[9, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨13243729875773676,[4, 12, 0, 9, 8, 1, 6]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨20933068657846133,[9, 8, 3, 1, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩]
def t29325 : CornerProof.Search := .done
def c29344 : Cut := ⟨29344,[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(6458161865649291,8610882487532388),(0,2719696793371278),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f29344 : AnnotatedLeaf := [⟨⟨22330535788664921,[0, 9, 8, 5, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨17314111050536540,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18003667134120770,[0, 9, 2, 1, 4, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14409280064605702,[0, 9, 8, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t29344 : CornerProof.Search := .done
def c29346 : Cut := ⟨29346,[(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-1359848396685640,0),(2152720621883097,3229080932824645)]⟩
def f29346 : AnnotatedLeaf := [⟨⟨23560730753923596,[0, 9, 8, 3, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨11437750972861841,[0, 9, 8, 2, 5, 1, 4, 7, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨19692523029218938,[0, 9, 2, 3, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨17366589281923559,[0, 9, 8, 2, 3, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 8 true) .terminal .terminal) .terminal)⟩]
def t29346 : CornerProof.Search := .done
def c29354 : Cut := ⟨29354,[(11790396253380733,14148475504056880),(127336279536511924,137947636164554584),(7074237752028440,8842797190035550),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-679924198342820,0),(2152720621883097,3229080932824645)]⟩
def f29354 : AnnotatedLeaf := [⟨⟨13361858370612740,[12, 0, 9, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨4175581141636848,[0, 9, 2, 5, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25884045161502147,[0, 9, 8, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28636109364176198,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t29354 : CornerProof.Search := .done
def c29364 : Cut := ⟨29364,[(58951981266903670,60131020892241743),(205152894808824767,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-9391327479918081,-8610882487532389),(1359848396685639,2719696793371278),(-3956500903485648,0)]⟩
def f29364 : AnnotatedLeaf := [⟨⟨9737876382505572,[0, 9, 7, 8, 3, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨43160658737100545,[0, 9, 2, 10, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4709367729960134,[0, 2, 10, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14449691188361682,[0, 2, 3, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩]
def t29364 : CornerProof.Search := .done
def c29376 : Cut := ⟨29376,[(63668139768255964,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def f29376 : AnnotatedLeaf := [⟨⟨1358115879923388,[0, 9, 7, 2, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7542499672826778,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨20207185531550772,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨42949792953626996,[0, 9, 7, 8, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩]
def t29376 : CornerProof.Search := .done
def c29378 : Cut := ⟨29378,[(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(0,4079545190056917),(0,4305441243766194)]⟩
def f29378 : AnnotatedLeaf := [⟨⟨17649595986910680,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25082392368327949,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨11512103096866718,[0, 8, 10, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨17813502585822587,[0, 9, 8, 10, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t29378 : CornerProof.Search := .done
def c29382 : Cut := ⟨29382,[(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(13598483966856391,21757574346970226),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(5036063453906241,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]⟩
def f29382 : AnnotatedLeaf := [⟨⟨17899785429787512,[0, 9, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨8891441972510792,[0, 9, 8, 10, 1, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4755101527265135,[0, 9, 10, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨40511265108364495,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t29382 : CornerProof.Search := .done
def c29387 : Cut := ⟨29387,[(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(3537118876014220,10611356628042660),(16318180760227669,19037877553598947),(6458161865649291,7534522176590839),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(1359848396685639,4079545190056917),(0,2152720621883097)]⟩
def f29387 : AnnotatedLeaf := [⟨⟨24749590262980919,[0, 9, 2, 3, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10588908696042566,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13594350310916811,[0, 8, 10, 3, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨23124744767987638,[0, 9, 8, 5, 3, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) .terminal)⟩]
def t29387 : CornerProof.Search := .done
def c29390 : Cut := ⟨29390,[(4716158501352293,7074237752028440),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]⟩
def f29390 : AnnotatedLeaf := [⟨⟨35762697150971069,[0, 9, 8, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17656496311829842,[0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11360586380264655,[0, 9, 8, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7277814194862368,[0, 9, 8, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t29390 : CornerProof.Search := .done
def c29396 : Cut := ⟨29396,[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,5439393586742556),(4380968410957048,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]⟩
def f29396 : AnnotatedLeaf := [⟨⟨2250944994447176,[0, 9, 8, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨7757151102957639,[0, 9, 8, 3, 11, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨3739458890614984,[0, 9, 2, 3, 1, 6, 7]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨58310039049908136,[0, 9, 2, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩]
def t29396 : CornerProof.Search := .done
def cuts : List Cut := [c29287,c29292,c29296,c29305,c29311,c29321,c29324,c29325,c29344,c29346,c29354,c29364,c29376,c29378,c29382,c29387,c29390,c29396]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29287,t29287,c29287.box),(f29292,t29292,c29292.box),(f29296,t29296,c29296.box),(f29305,t29305,c29305.box),(f29311,t29311,c29311.box),(f29321,t29321,c29321.box),(f29324,t29324,c29324.box),(f29325,t29325,c29325.box),(f29344,t29344,c29344.box),(f29346,t29346,c29346.box),(f29354,t29354,c29354.box),(f29364,t29364,c29364.box),(f29376,t29376,c29376.box),(f29378,t29378,c29378.box),(f29382,t29382,c29382.box),(f29387,t29387,c29387.box),(f29390,t29390,c29390.box),(f29396,t29396,c29396.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29287 : FifthStrict.CornerKernel.rawCheck f29287 t29287 c29287.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29287 : StrictCut c29287 := physical c29287 f29287 t29287 check29287
theorem check29292 : FifthStrict.CornerKernel.rawCheck f29292 t29292 c29292.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29292 : StrictCut c29292 := physical c29292 f29292 t29292 check29292
theorem check29296 : FifthStrict.CornerKernel.rawCheck f29296 t29296 c29296.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29296 : StrictCut c29296 := physical c29296 f29296 t29296 check29296
theorem check29305 : FifthStrict.CornerKernel.rawCheck f29305 t29305 c29305.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29305 : StrictCut c29305 := physical c29305 f29305 t29305 check29305
theorem check29311 : FifthStrict.CornerKernel.rawCheck f29311 t29311 c29311.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29311 : StrictCut c29311 := physical c29311 f29311 t29311 check29311
theorem check29321 : FifthStrict.CornerKernel.rawCheck f29321 t29321 c29321.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29321 : StrictCut c29321 := physical c29321 f29321 t29321 check29321
theorem check29324 : FifthStrict.CornerKernel.rawCheck f29324 t29324 c29324.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29324 : StrictCut c29324 := physical c29324 f29324 t29324 check29324
theorem check29325 : FifthStrict.CornerKernel.rawCheck f29325 t29325 c29325.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29325 : StrictCut c29325 := physical c29325 f29325 t29325 check29325
theorem check29344 : FifthStrict.CornerKernel.rawCheck f29344 t29344 c29344.box = true := check_of_batch batchCheckOK 8 rfl
theorem area29344 : StrictCut c29344 := physical c29344 f29344 t29344 check29344
theorem check29346 : FifthStrict.CornerKernel.rawCheck f29346 t29346 c29346.box = true := check_of_batch batchCheckOK 9 rfl
theorem area29346 : StrictCut c29346 := physical c29346 f29346 t29346 check29346
theorem check29354 : FifthStrict.CornerKernel.rawCheck f29354 t29354 c29354.box = true := check_of_batch batchCheckOK 10 rfl
theorem area29354 : StrictCut c29354 := physical c29354 f29354 t29354 check29354
theorem check29364 : FifthStrict.CornerKernel.rawCheck f29364 t29364 c29364.box = true := check_of_batch batchCheckOK 11 rfl
theorem area29364 : StrictCut c29364 := physical c29364 f29364 t29364 check29364
theorem check29376 : FifthStrict.CornerKernel.rawCheck f29376 t29376 c29376.box = true := check_of_batch batchCheckOK 12 rfl
theorem area29376 : StrictCut c29376 := physical c29376 f29376 t29376 check29376
theorem check29378 : FifthStrict.CornerKernel.rawCheck f29378 t29378 c29378.box = true := check_of_batch batchCheckOK 13 rfl
theorem area29378 : StrictCut c29378 := physical c29378 f29378 t29378 check29378
theorem check29382 : FifthStrict.CornerKernel.rawCheck f29382 t29382 c29382.box = true := check_of_batch batchCheckOK 14 rfl
theorem area29382 : StrictCut c29382 := physical c29382 f29382 t29382 check29382
theorem check29387 : FifthStrict.CornerKernel.rawCheck f29387 t29387 c29387.box = true := check_of_batch batchCheckOK 15 rfl
theorem area29387 : StrictCut c29387 := physical c29387 f29387 t29387 check29387
theorem check29390 : FifthStrict.CornerKernel.rawCheck f29390 t29390 c29390.box = true := check_of_batch batchCheckOK 16 rfl
theorem area29390 : StrictCut c29390 := physical c29390 f29390 t29390 check29390
theorem check29396 : FifthStrict.CornerKernel.rawCheck f29396 t29396 c29396.box = true := check_of_batch batchCheckOK 17 rfl
theorem area29396 : StrictCut c29396 := physical c29396 f29396 t29396 check29396
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29287
  · exact area29292
  · exact area29296
  · exact area29305
  · exact area29311
  · exact area29321
  · exact area29324
  · exact area29325
  · exact area29344
  · exact area29346
  · exact area29354
  · exact area29364
  · exact area29376
  · exact area29378
  · exact area29382
  · exact area29387
  · exact area29390
  · exact area29396
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0543
