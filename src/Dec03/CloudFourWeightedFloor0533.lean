import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0533
def c27751 : Cut := ⟨27751,[(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f27751 : AnnotatedLeaf := [⟨⟨19050243789657361,[0, 9, 2, 5, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10048484234747886,[0, 9, 8, 5, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨17215774106696463,[0, 9, 2, 8, 5, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨25743091906826224,[0, 9, 2, 8, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 8 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t27751 : CornerProof.Search := .done
def c27754 : Cut := ⟨27754,[(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-4759469388399738,-4419507289228328),(9687242798473936,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f27754 : AnnotatedLeaf := [⟨⟨3925735121077619,[0, 9, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨36204892087849796,[0, 9, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5896007716296534,[0, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26030959112703985,[0, 9, 2, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t27754 : CornerProof.Search := .done
def c27755 : Cut := ⟨27755,[(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f27755 : AnnotatedLeaf := [⟨⟨28740667498562508,[0, 9, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17545447399252772,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4563478190979321,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21208000949133333,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t27755 : CornerProof.Search := .done
def c27758 : Cut := ⟨27758,[(2358079250676146,3537118876014219),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-3399620991714099,-2719696793371279),(8610882487532388,10763603109415485),(0,679924198342819),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f27758 : AnnotatedLeaf := [⟨⟨28740667498562508,[0, 9, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17545447399252772,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4563478190979321,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21208000949133333,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t27758 : CornerProof.Search := .done
def c27785 : Cut := ⟨27785,[(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(271787553768196,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f27785 : AnnotatedLeaf := [⟨⟨15119015502013448,[2, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9023197553826886,[2, 1, 6, 4, 7, 12, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31682358679127488,[2, 5, 10, 1, 4, 7, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16233022302960112,[4, 0, 2, 5, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩]
def t27785 : CornerProof.Search := .done
def c27790 : Cut := ⟨27790,[(0,2358079250676146),(116724922908469264,120262041784483484),(0,14148475504056880),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(0,2719696793371278),(0,6458161865649291)]⟩
def f27790 : AnnotatedLeaf := [⟨⟨7196316760497281,[4, 0, 8, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7981397650252997,[0, 9, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨39088255456287241,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨17791624170890415,[0, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t27790 : CornerProof.Search := .done
def c27796 : Cut := ⟨27796,[(1179039625338073,2358079250676146),(122030601222490594,122914880941494149),(5305678314021330,10611356628042660),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-2719696793371279,0),(1076360310941548,3229080932824645)]⟩
def f27796 : AnnotatedLeaf := [⟨⟨19673167907441619,[0, 9, 2, 5, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9082045468586142,[4, 0, 9, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7496662460668303,[0, 9, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨35805718201231870,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t27796 : CornerProof.Search := .done
def c27798 : Cut := ⟨27798,[(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-2719696793371279,0),(8610882487532388,9149062643003162),(0,2719696793371278),(10763603109415485,11301783264886259),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f27798 : AnnotatedLeaf := [⟨⟨8101075442059612,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5654742174095734,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨53282646718638042,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5019129703134546,[4, 0, 9, 2, 3, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t27798 : CornerProof.Search := .done
def c27799 : Cut := ⟨27799,[(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,8842797190035550),(-679924198342820,-339962099171410),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f27799 : AnnotatedLeaf := [⟨⟨9286252096771909,[4, 12, 0, 9, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9668924182471350,[4, 12, 0, 9, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨40376189946124857,[4, 7, 12, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12726227812559818,[4, 7, 12, 0, 9, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩]
def t27799 : CornerProof.Search := .done
def c27800 : Cut := ⟨27800,[(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,8842797190035550),(-339962099171410,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f27800 : AnnotatedLeaf := [⟨⟨9286252096771909,[4, 12, 0, 9, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9668924182471350,[4, 12, 0, 9, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨40376189946124857,[4, 7, 12, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12726227812559818,[4, 7, 12, 0, 9, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩]
def t27800 : CornerProof.Search := .done
def c27801 : Cut := ⟨27801,[(2358079250676146,3537118876014219),(121698996327864260,122030601222490594),(5305678314021330,7074237752028440),(-679924198342820,-339962099171410),(10763603109415485,10898148148283178),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,-679924198342820),(2721194510463356,3229080932824645)]⟩
def f27801 : AnnotatedLeaf := [⟨⟨19673167907441619,[0, 9, 2, 5, 10, 1, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨9082045468586142,[4, 0, 9, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7496662460668303,[0, 9, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨35805718201231870,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t27801 : CornerProof.Search := .done
def c27802 : Cut := ⟨27802,[(2358079250676146,4716158501352293),(120262041784483484,134410517288540364),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f27802 : AnnotatedLeaf := [⟨⟨22894176224785187,[0, 9, 8, 10, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9208623207240875,[0, 9, 8, 5, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14300260715169261,[0, 9, 2, 3, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25654533890732612,[0, 9, 8, 5, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t27802 : CornerProof.Search := .done
def c27814 : Cut := ⟨27814,[(9432317002704587,14148475504056880),(134410517288540364,137947636164554584),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
def f27814 : AnnotatedLeaf := [⟨⟨12451814815174806,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11513700025752087,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17319658658010156,[0, 9, 8, 3, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨30772420538990884,[0, 9, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t27814 : CornerProof.Search := .done
def c27817 : Cut := ⟨27817,[(9432317002704587,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
def f27817 : AnnotatedLeaf := [⟨⟨32183740350543526,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨1573403724298195,[0, 9, 8, 3, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22493604646151612,[0, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨15806845316934600,[0, 9, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t27817 : CornerProof.Search := .done
def c27820 : Cut := ⟨27820,[(15327515129394953,16506554754733027),(159170349420639905,160054629139643460),(7074237752028440,10611356628042660),(6799241983428195,7479166181771014),(3229080932824645,4305441243766194),(-1019886297514230,-679924198342820),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]⟩
def f27820 : AnnotatedLeaf := [⟨⟨24413229953640296,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨9684771150940841,[0, 9, 8, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17224265013289922,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨20735327920056875,[0, 8, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t27820 : CornerProof.Search := .done
def c27829 : Cut := ⟨27829,[(60131020892241743,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f27829 : AnnotatedLeaf := [⟨⟨5566556932024056,[0, 7, 2, 8, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2731288911965652,[0, 7, 8, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨40416613382953797,[0, 7, 2, 8, 1, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23343134810984428,[0, 2, 8, 1, 3, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t27829 : CornerProof.Search := .done
def c27841 : Cut := ⟨27841,[(14148475504056880,18864634005409174),(153864671106618575,155633230544625685),(0,7074237752028440),(11558711371827932,12238635570170752),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f27841 : AnnotatedLeaf := [⟨⟨30974151640937601,[0, 8, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14889200343850839,[0, 9, 2, 10, 3, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7755390735935293,[0, 9, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18438851317204201,[0, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩]
def t27841 : CornerProof.Search := .done
def c27842 : Cut := ⟨27842,[(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5779355685913965,6119317785085375),(-8610882487532389,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
def f27842 : AnnotatedLeaf := [⟨⟨15595016063129967,[0, 9, 8, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16461757589556710,[0, 9, 8, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨4710452619676149,[0, 9, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35290367765565107,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t27842 : CornerProof.Search := .done
def cuts : List Cut := [c27751,c27754,c27755,c27758,c27785,c27790,c27796,c27798,c27799,c27800,c27801,c27802,c27814,c27817,c27820,c27829,c27841,c27842]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27751,t27751,c27751.box),(f27754,t27754,c27754.box),(f27755,t27755,c27755.box),(f27758,t27758,c27758.box),(f27785,t27785,c27785.box),(f27790,t27790,c27790.box),(f27796,t27796,c27796.box),(f27798,t27798,c27798.box),(f27799,t27799,c27799.box),(f27800,t27800,c27800.box),(f27801,t27801,c27801.box),(f27802,t27802,c27802.box),(f27814,t27814,c27814.box),(f27817,t27817,c27817.box),(f27820,t27820,c27820.box),(f27829,t27829,c27829.box),(f27841,t27841,c27841.box),(f27842,t27842,c27842.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27751 : FifthStrict.CornerKernel.rawCheck f27751 t27751 c27751.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27751 : StrictCut c27751 := physical c27751 f27751 t27751 check27751
theorem check27754 : FifthStrict.CornerKernel.rawCheck f27754 t27754 c27754.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27754 : StrictCut c27754 := physical c27754 f27754 t27754 check27754
theorem check27755 : FifthStrict.CornerKernel.rawCheck f27755 t27755 c27755.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27755 : StrictCut c27755 := physical c27755 f27755 t27755 check27755
theorem check27758 : FifthStrict.CornerKernel.rawCheck f27758 t27758 c27758.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27758 : StrictCut c27758 := physical c27758 f27758 t27758 check27758
theorem check27785 : FifthStrict.CornerKernel.rawCheck f27785 t27785 c27785.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27785 : StrictCut c27785 := physical c27785 f27785 t27785 check27785
theorem check27790 : FifthStrict.CornerKernel.rawCheck f27790 t27790 c27790.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27790 : StrictCut c27790 := physical c27790 f27790 t27790 check27790
theorem check27796 : FifthStrict.CornerKernel.rawCheck f27796 t27796 c27796.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27796 : StrictCut c27796 := physical c27796 f27796 t27796 check27796
theorem check27798 : FifthStrict.CornerKernel.rawCheck f27798 t27798 c27798.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27798 : StrictCut c27798 := physical c27798 f27798 t27798 check27798
theorem check27799 : FifthStrict.CornerKernel.rawCheck f27799 t27799 c27799.box = true := check_of_batch batchCheckOK 8 rfl
theorem area27799 : StrictCut c27799 := physical c27799 f27799 t27799 check27799
theorem check27800 : FifthStrict.CornerKernel.rawCheck f27800 t27800 c27800.box = true := check_of_batch batchCheckOK 9 rfl
theorem area27800 : StrictCut c27800 := physical c27800 f27800 t27800 check27800
theorem check27801 : FifthStrict.CornerKernel.rawCheck f27801 t27801 c27801.box = true := check_of_batch batchCheckOK 10 rfl
theorem area27801 : StrictCut c27801 := physical c27801 f27801 t27801 check27801
theorem check27802 : FifthStrict.CornerKernel.rawCheck f27802 t27802 c27802.box = true := check_of_batch batchCheckOK 11 rfl
theorem area27802 : StrictCut c27802 := physical c27802 f27802 t27802 check27802
theorem check27814 : FifthStrict.CornerKernel.rawCheck f27814 t27814 c27814.box = true := check_of_batch batchCheckOK 12 rfl
theorem area27814 : StrictCut c27814 := physical c27814 f27814 t27814 check27814
theorem check27817 : FifthStrict.CornerKernel.rawCheck f27817 t27817 c27817.box = true := check_of_batch batchCheckOK 13 rfl
theorem area27817 : StrictCut c27817 := physical c27817 f27817 t27817 check27817
theorem check27820 : FifthStrict.CornerKernel.rawCheck f27820 t27820 c27820.box = true := check_of_batch batchCheckOK 14 rfl
theorem area27820 : StrictCut c27820 := physical c27820 f27820 t27820 check27820
theorem check27829 : FifthStrict.CornerKernel.rawCheck f27829 t27829 c27829.box = true := check_of_batch batchCheckOK 15 rfl
theorem area27829 : StrictCut c27829 := physical c27829 f27829 t27829 check27829
theorem check27841 : FifthStrict.CornerKernel.rawCheck f27841 t27841 c27841.box = true := check_of_batch batchCheckOK 16 rfl
theorem area27841 : StrictCut c27841 := physical c27841 f27841 t27841 check27841
theorem check27842 : FifthStrict.CornerKernel.rawCheck f27842 t27842 c27842.box = true := check_of_batch batchCheckOK 17 rfl
theorem area27842 : StrictCut c27842 := physical c27842 f27842 t27842 check27842
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27751
  · exact area27754
  · exact area27755
  · exact area27758
  · exact area27785
  · exact area27790
  · exact area27796
  · exact area27798
  · exact area27799
  · exact area27800
  · exact area27801
  · exact area27802
  · exact area27814
  · exact area27817
  · exact area27820
  · exact area27829
  · exact area27841
  · exact area27842
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0533
