import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0485
def c16285 : Cut := ⟨16285,[(66026219018932111,70742377520284405),(348406209287400683,350174768725407793),(7074237752028440,7958517471031995),(1359848396685639,2719696793371278),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f16285 : AnnotatedLeaf := [⟨⟨961284981781323,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨20483194075062522,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3072497186906842,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨47540617794177246,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t16285 : CornerProof.Search := .done
def c16306 : Cut := ⟨16306,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-4305441243766195,0)]⟩
def f16306 : AnnotatedLeaf := [⟨⟨11943628357443758,[4, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨3168167045704683,[4, 0, 2, 7, 10, 1, 11, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨1161236230382883,[4, 0, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨55784562404396610,[4, 0, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t16306 : CornerProof.Search := .done
def c16330 : Cut := ⟨16330,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(11558711371827932,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,4759469388399736),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f16330 : AnnotatedLeaf := [⟨⟨24998419907000662,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8589699356325088,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22213612304002276,[0, 9, 6, 2, 10, 1, 3, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16255862470599908,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t16330 : CornerProof.Search := .done
def c16338 : Cut := ⟨16338,[(56593902016227524,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f16338 : AnnotatedLeaf := [⟨⟨2359358959326564,[2, 10, 1, 7, 0, 8]⟩,(.rotate 3 .terminal)⟩,⟨⟨5163173193904334,[0, 2, 10, 1, 7]⟩,.terminal⟩,⟨⟨4565167581271540,[0, 8, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨59969894303425496,[0, 2, 10, 11, 4]⟩,.terminal⟩]
def t16338 : CornerProof.Search := .done
def c16339 : Cut := ⟨16339,[(56593902016227524,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f16339 : AnnotatedLeaf := [⟨⟨2359358959326564,[2, 10, 1, 7, 0, 8]⟩,(.rotate 3 .terminal)⟩,⟨⟨5163173193904334,[0, 2, 10, 1, 7]⟩,.terminal⟩,⟨⟨4565167581271540,[0, 8, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨59969894303425496,[0, 2, 10, 11, 4]⟩,.terminal⟩]
def t16339 : CornerProof.Search := .done
def c16340 : Cut := ⟨16340,[(56593902016227524,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(5439393586742556,10878787173485113),(-4283923405034589,0),(-5439393586742557,0),(-4305441243766195,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f16340 : AnnotatedLeaf := [⟨⟨2359358959326564,[2, 10, 1, 7, 0, 8]⟩,(.rotate 3 .terminal)⟩,⟨⟨5163173193904334,[0, 2, 10, 1, 7]⟩,.terminal⟩,⟨⟨4565167581271540,[0, 8, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨59969894303425496,[0, 2, 10, 11, 4]⟩,.terminal⟩]
def t16340 : CornerProof.Search := .done
def c16343 : Cut := ⟨16343,[(56593902016227524,58951981266903670),(91965090776369723,99039328528398163),(0,7074237752028440),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f16343 : AnnotatedLeaf := [⟨⟨2359358959326564,[2, 10, 1, 7, 0, 8]⟩,(.rotate 3 .terminal)⟩,⟨⟨5163173193904334,[0, 2, 10, 1, 7]⟩,.terminal⟩,⟨⟨4565167581271540,[0, 8, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨59969894303425496,[0, 2, 10, 11, 4]⟩,.terminal⟩]
def t16343 : CornerProof.Search := .done
def c16344 : Cut := ⟨16344,[(56593902016227524,58951981266903670),(91965090776369723,99039328528398163),(0,7074237752028440),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f16344 : AnnotatedLeaf := [⟨⟨2359358959326564,[2, 10, 1, 7, 0, 8]⟩,(.rotate 3 .terminal)⟩,⟨⟨5163173193904334,[0, 2, 10, 1, 7]⟩,.terminal⟩,⟨⟨4565167581271540,[0, 8, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨59969894303425496,[0, 2, 10, 11, 4]⟩,.terminal⟩]
def t16344 : CornerProof.Search := .done
def c16345 : Cut := ⟨16345,[(56593902016227524,58951981266903670),(91965090776369723,99039328528398163),(0,7074237752028440),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f16345 : AnnotatedLeaf := [⟨⟨2359358959326564,[2, 10, 1, 7, 0, 8]⟩,(.rotate 3 .terminal)⟩,⟨⟨5163173193904334,[0, 2, 10, 1, 7]⟩,.terminal⟩,⟨⟨4565167581271540,[0, 8, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨59969894303425496,[0, 2, 10, 11, 4]⟩,.terminal⟩]
def t16345 : CornerProof.Search := .done
def c16351 : Cut := ⟨16351,[(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10066027953053113,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
def f16351 : AnnotatedLeaf := [⟨⟨11501897363650344,[0, 5, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3713689005316793,[0, 5, 1, 11, 7, 4, 12]⟩,(.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨38661762265732246,[5, 1, 3, 7, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18180245403228550,[2, 10, 1, 3, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t16351 : CornerProof.Search := .done
def c16357 : Cut := ⟨16357,[(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9885693735910033,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,0)]⟩
def f16357 : AnnotatedLeaf := [⟨⟨17396493039334111,[0, 5, 1, 11, 7, 4, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨33870410364346480,[0, 9, 5, 10, 3, 7, 4, 12]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩,⟨⟨8089885474166274,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12700805160081069,[0, 9, 2, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t16357 : CornerProof.Search := .done
def c16369 : Cut := ⟨16369,[(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f16369 : AnnotatedLeaf := [⟨⟨32641061404968869,[0, 9, 5, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2390900081446440,[0, 5, 3, 4]⟩,.terminal⟩,⟨⟨17404897476814725,[0, 5, 10, 11, 7, 4]⟩,.terminal⟩,⟨⟨19620735074697900,[0, 9, 5, 10, 11, 4]⟩,(.rotate 3 .terminal)⟩]
def t16369 : CornerProof.Search := .done
def c16405 : Cut := ⟨16405,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-12238635570170754,-11558711371827934),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f16405 : AnnotatedLeaf := [⟨⟨11870414743424680,[7, 0, 9, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨32161903192428997,[7, 0, 9, 2, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨26399963313583641,[9, 2, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1625312788490616,[9, 2, 8, 5, 3, 10, 1, 4, 7, 12]⟩,(.cut 2 8 true (.side 5 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩]
def t16405 : CornerProof.Search := .done
def c16412 : Cut := ⟨16412,[(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f16412 : AnnotatedLeaf := [⟨⟨19137078090389458,[2, 1, 11, 6, 4, 7, 12, 9, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨5412033678574325,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨16929793008342645,[0, 2, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨30578689260621505,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t16412 : CornerProof.Search := .done
def c16442 : Cut := ⟨16442,[(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-5439393586742557,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f16442 : AnnotatedLeaf := [⟨⟨7813844144449236,[0, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11636874928226251,[0, 9, 5, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10386128106011107,[0, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨42220746859241341,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t16442 : CornerProof.Search := .done
def c16443 : Cut := ⟨16443,[(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f16443 : AnnotatedLeaf := [⟨⟨7813844144449236,[0, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11636874928226251,[0, 9, 5, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10386128106011107,[0, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨42220746859241341,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t16443 : CornerProof.Search := .done
def c16447 : Cut := ⟨16447,[(0,2358079250676146),(121146321503487039,122030601222490594),(0,10611356628042660),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(581749779705807,4305441243766194)]⟩
def f16447 : AnnotatedLeaf := [⟨⟨33440899440369871,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨11199170501588506,[9, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨11372285052039029,[9, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨16045239043930528,[7, 0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t16447 : CornerProof.Search := .done
def c16479 : Cut := ⟨16479,[(0,2358079250676146),(122030601222490594,123799160660497704),(6189958033024885,7074237752028440),(12238635570170752,16318180760227669),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(0,4079545190056917),(2152720621883097,3229080932824645)]⟩
def f16479 : AnnotatedLeaf := [⟨⟨24892166420071146,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨75760417546994,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨34224520154256382,[0, 9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12865147046053412,[0, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t16479 : CornerProof.Search := .done
def cuts : List Cut := [c16285,c16306,c16330,c16338,c16339,c16340,c16343,c16344,c16345,c16351,c16357,c16369,c16405,c16412,c16442,c16443,c16447,c16479]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16285,t16285,c16285.box),(f16306,t16306,c16306.box),(f16330,t16330,c16330.box),(f16338,t16338,c16338.box),(f16339,t16339,c16339.box),(f16340,t16340,c16340.box),(f16343,t16343,c16343.box),(f16344,t16344,c16344.box),(f16345,t16345,c16345.box),(f16351,t16351,c16351.box),(f16357,t16357,c16357.box),(f16369,t16369,c16369.box),(f16405,t16405,c16405.box),(f16412,t16412,c16412.box),(f16442,t16442,c16442.box),(f16443,t16443,c16443.box),(f16447,t16447,c16447.box),(f16479,t16479,c16479.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16285 : FifthStrict.CornerKernel.rawCheck f16285 t16285 c16285.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16285 : StrictCut c16285 := physical c16285 f16285 t16285 check16285
theorem check16306 : FifthStrict.CornerKernel.rawCheck f16306 t16306 c16306.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16306 : StrictCut c16306 := physical c16306 f16306 t16306 check16306
theorem check16330 : FifthStrict.CornerKernel.rawCheck f16330 t16330 c16330.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16330 : StrictCut c16330 := physical c16330 f16330 t16330 check16330
theorem check16338 : FifthStrict.CornerKernel.rawCheck f16338 t16338 c16338.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16338 : StrictCut c16338 := physical c16338 f16338 t16338 check16338
theorem check16339 : FifthStrict.CornerKernel.rawCheck f16339 t16339 c16339.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16339 : StrictCut c16339 := physical c16339 f16339 t16339 check16339
theorem check16340 : FifthStrict.CornerKernel.rawCheck f16340 t16340 c16340.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16340 : StrictCut c16340 := physical c16340 f16340 t16340 check16340
theorem check16343 : FifthStrict.CornerKernel.rawCheck f16343 t16343 c16343.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16343 : StrictCut c16343 := physical c16343 f16343 t16343 check16343
theorem check16344 : FifthStrict.CornerKernel.rawCheck f16344 t16344 c16344.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16344 : StrictCut c16344 := physical c16344 f16344 t16344 check16344
theorem check16345 : FifthStrict.CornerKernel.rawCheck f16345 t16345 c16345.box = true := check_of_batch batchCheckOK 8 rfl
theorem area16345 : StrictCut c16345 := physical c16345 f16345 t16345 check16345
theorem check16351 : FifthStrict.CornerKernel.rawCheck f16351 t16351 c16351.box = true := check_of_batch batchCheckOK 9 rfl
theorem area16351 : StrictCut c16351 := physical c16351 f16351 t16351 check16351
theorem check16357 : FifthStrict.CornerKernel.rawCheck f16357 t16357 c16357.box = true := check_of_batch batchCheckOK 10 rfl
theorem area16357 : StrictCut c16357 := physical c16357 f16357 t16357 check16357
theorem check16369 : FifthStrict.CornerKernel.rawCheck f16369 t16369 c16369.box = true := check_of_batch batchCheckOK 11 rfl
theorem area16369 : StrictCut c16369 := physical c16369 f16369 t16369 check16369
theorem check16405 : FifthStrict.CornerKernel.rawCheck f16405 t16405 c16405.box = true := check_of_batch batchCheckOK 12 rfl
theorem area16405 : StrictCut c16405 := physical c16405 f16405 t16405 check16405
theorem check16412 : FifthStrict.CornerKernel.rawCheck f16412 t16412 c16412.box = true := check_of_batch batchCheckOK 13 rfl
theorem area16412 : StrictCut c16412 := physical c16412 f16412 t16412 check16412
theorem check16442 : FifthStrict.CornerKernel.rawCheck f16442 t16442 c16442.box = true := check_of_batch batchCheckOK 14 rfl
theorem area16442 : StrictCut c16442 := physical c16442 f16442 t16442 check16442
theorem check16443 : FifthStrict.CornerKernel.rawCheck f16443 t16443 c16443.box = true := check_of_batch batchCheckOK 15 rfl
theorem area16443 : StrictCut c16443 := physical c16443 f16443 t16443 check16443
theorem check16447 : FifthStrict.CornerKernel.rawCheck f16447 t16447 c16447.box = true := check_of_batch batchCheckOK 16 rfl
theorem area16447 : StrictCut c16447 := physical c16447 f16447 t16447 check16447
theorem check16479 : FifthStrict.CornerKernel.rawCheck f16479 t16479 c16479.box = true := check_of_batch batchCheckOK 17 rfl
theorem area16479 : StrictCut c16479 := physical c16479 f16479 t16479 check16479
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16285
  · exact area16306
  · exact area16330
  · exact area16338
  · exact area16339
  · exact area16340
  · exact area16343
  · exact area16344
  · exact area16345
  · exact area16351
  · exact area16357
  · exact area16369
  · exact area16405
  · exact area16412
  · exact area16442
  · exact area16443
  · exact area16447
  · exact area16479
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0485
