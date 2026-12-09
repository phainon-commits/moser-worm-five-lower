import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0245
def c9111 : Cut := ⟨9111,[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]⟩
def f9111 : AnnotatedLeaf := [⟨⟨22767281527541879,[0, 5, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5297973496798907,[0, 8, 5, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨43992339013587148,[0, 8, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t9111 : CornerProof.Search := .done
def c9113 : Cut := ⟨9113,[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-1614540466412324,-1076360310941549)]⟩
def f9113 : AnnotatedLeaf := [⟨⟨47323134237104778,[0, 9, 2, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨23181649059163305,[0, 8, 5, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨1552810741659852,[0, 9, 8, 5, 1, 3, 11, 4, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t9113 : CornerProof.Search := .done
def c9116 : Cut := ⟨9116,[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-1614540466412324,-1076360310941549)]⟩
def f9116 : AnnotatedLeaf := [⟨⟨42813343756808053,[2, 10, 11, 7, 12, 0]⟩,.terminal⟩,⟨⟨24810460771429271,[0, 8, 5, 10, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨4433789509690611,[0, 5, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t9116 : CornerProof.Search := .done
def c9123 : Cut := ⟨9123,[(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-1614540466412324,-1076360310941549)]⟩
def f9123 : AnnotatedLeaf := [⟨⟨38446748169730592,[0, 8, 2, 10, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨9502977263115335,[0, 5, 10, 11, 4]⟩,.terminal⟩,⟨⟨24107868605082007,[0, 5, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t9123 : CornerProof.Search := .done
def c9124 : Cut := ⟨9124,[(66026219018932111,70742377520284405),(86659412462348393,87543692181351948),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-9149062643003164,-8610882487532389),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f9124 : AnnotatedLeaf := [⟨⟨9893650551616482,[0, 9, 2, 1, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨46751528124292418,[0, 9, 8, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨15412415362019034,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t9124 : CornerProof.Search := .done
def c9129 : Cut := ⟨9129,[(66026219018932111,70742377520284405),(86659412462348393,88427971900355503),(0,3537118876014220),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f9129 : AnnotatedLeaf := [⟨⟨15989800773358953,[0, 2, 5, 10, 11, 1, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6165279169161393,[0, 2, 5, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨49902514095407588,[0, 9, 2, 5, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9129 : CornerProof.Search := .done
def c9132 : Cut := ⟨9132,[(66026219018932111,70742377520284405),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(6799241983428195,8159090380113834),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f9132 : AnnotatedLeaf := [⟨⟨9893650551616482,[0, 9, 2, 1, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨46751528124292418,[0, 9, 8, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨15412415362019034,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t9132 : CornerProof.Search := .done
def c9133 : Cut := ⟨9133,[(66026219018932111,70742377520284405),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f9133 : AnnotatedLeaf := [⟨⟨9893650551616482,[0, 9, 2, 1, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨46751528124292418,[0, 9, 8, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨15412415362019034,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t9133 : CornerProof.Search := .done
def c9138 : Cut := ⟨9138,[(66026219018932111,70742377520284405),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(5439393586742556,6799241983428195),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f9138 : AnnotatedLeaf := [⟨⟨9893650551616482,[0, 9, 2, 1, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨46751528124292418,[0, 9, 8, 5, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15412415362019034,[0, 9, 2, 10, 1, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t9138 : CornerProof.Search := .done
def c9139 : Cut := ⟨9139,[(66026219018932111,70742377520284405),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(6799241983428195,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f9139 : AnnotatedLeaf := [⟨⟨13774149658313497,[0, 9, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1983750826052271,[0, 9, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨56299693553562166,[0, 9, 8, 5, 1, 11, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t9139 : CornerProof.Search := .done
def c9142 : Cut := ⟨9142,[(66026219018932111,70742377520284405),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f9142 : AnnotatedLeaf := [⟨⟨22015764344513090,[0, 9, 2, 5, 10, 11, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨22889973416449507,[0, 8, 5, 10, 11, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨27151856276965338,[0, 9, 8, 5, 10, 11, 7]⟩,(.rotate 4 .terminal)⟩]
def t9142 : CornerProof.Search := .done
def c9143 : Cut := ⟨9143,[(66026219018932111,70742377520284405),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f9143 : AnnotatedLeaf := [⟨⟨13611024366119594,[0, 9, 2, 5, 1, 11, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨18972204838853532,[0, 9, 2, 5, 10, 3, 1, 7, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨39474364832954808,[0, 9, 8, 2, 5, 1, 11, 7, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t9143 : CornerProof.Search := .done
def c9145 : Cut := ⟨9145,[(66026219018932111,70742377520284405),(339563412097365133,340447691816368688),(5305678314021330,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f9145 : AnnotatedLeaf := [⟨⟨27889943753795252,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨14642706317269354,[0, 9, 6, 2, 1, 3, 5]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29524943966863328,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t9145 : CornerProof.Search := .done
def c9167 : Cut := ⟨9167,[(0,589519812669036),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,9458014621472362),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(984935797354046,2152720621883097)]⟩
def f9167 : AnnotatedLeaf := [⟨⟨6903127885127037,[0, 9, 2, 8, 10, 1, 4, 7]⟩,(.rotate 7 .terminal)⟩,⟨⟨11946604408135119,[0, 9, 2, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 3 8 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨53207861744665779,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t9167 : CornerProof.Search := .done
def c9169 : Cut := ⟨9169,[(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f9169 : AnnotatedLeaf := [⟨⟨1627693787570412,[0, 2, 8, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5828760254891014,[0, 2, 8, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨64601139995466509,[4, 7, 12, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t9169 : CornerProof.Search := .done
def c9170 : Cut := ⟨9170,[(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f9170 : AnnotatedLeaf := [⟨⟨1627693787570412,[0, 2, 8, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨5828760254891014,[0, 2, 8, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨64601139995466509,[4, 7, 12, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t9170 : CornerProof.Search := .done
def c9171 : Cut := ⟨9171,[(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-2719696793371279,0),(4305441243766194,6458161865649291)]⟩
def f9171 : AnnotatedLeaf := [⟨⟨1627693787570412,[0, 2, 8, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5828760254891014,[0, 2, 8, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨64601139995466509,[4, 7, 12, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t9171 : CornerProof.Search := .done
def c9172 : Cut := ⟨9172,[(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f9172 : AnnotatedLeaf := [⟨⟨1627693787570412,[0, 2, 8, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨5828760254891014,[0, 2, 8, 5, 10, 1, 4, 7, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨64601139995466509,[4, 7, 12, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t9172 : CornerProof.Search := .done
def cuts : List Cut := [c9111,c9113,c9116,c9123,c9124,c9129,c9132,c9133,c9138,c9139,c9142,c9143,c9145,c9167,c9169,c9170,c9171,c9172]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9111,t9111,c9111.box),(f9113,t9113,c9113.box),(f9116,t9116,c9116.box),(f9123,t9123,c9123.box),(f9124,t9124,c9124.box),(f9129,t9129,c9129.box),(f9132,t9132,c9132.box),(f9133,t9133,c9133.box),(f9138,t9138,c9138.box),(f9139,t9139,c9139.box),(f9142,t9142,c9142.box),(f9143,t9143,c9143.box),(f9145,t9145,c9145.box),(f9167,t9167,c9167.box),(f9169,t9169,c9169.box),(f9170,t9170,c9170.box),(f9171,t9171,c9171.box),(f9172,t9172,c9172.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9111 : FifthStrict.CornerKernel.rawCheck f9111 t9111 c9111.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9111 : StrictCut c9111 := physical c9111 f9111 t9111 check9111
theorem check9113 : FifthStrict.CornerKernel.rawCheck f9113 t9113 c9113.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9113 : StrictCut c9113 := physical c9113 f9113 t9113 check9113
theorem check9116 : FifthStrict.CornerKernel.rawCheck f9116 t9116 c9116.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9116 : StrictCut c9116 := physical c9116 f9116 t9116 check9116
theorem check9123 : FifthStrict.CornerKernel.rawCheck f9123 t9123 c9123.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9123 : StrictCut c9123 := physical c9123 f9123 t9123 check9123
theorem check9124 : FifthStrict.CornerKernel.rawCheck f9124 t9124 c9124.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9124 : StrictCut c9124 := physical c9124 f9124 t9124 check9124
theorem check9129 : FifthStrict.CornerKernel.rawCheck f9129 t9129 c9129.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9129 : StrictCut c9129 := physical c9129 f9129 t9129 check9129
theorem check9132 : FifthStrict.CornerKernel.rawCheck f9132 t9132 c9132.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9132 : StrictCut c9132 := physical c9132 f9132 t9132 check9132
theorem check9133 : FifthStrict.CornerKernel.rawCheck f9133 t9133 c9133.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9133 : StrictCut c9133 := physical c9133 f9133 t9133 check9133
theorem check9138 : FifthStrict.CornerKernel.rawCheck f9138 t9138 c9138.box = true := check_of_batch batchCheckOK 8 rfl
theorem area9138 : StrictCut c9138 := physical c9138 f9138 t9138 check9138
theorem check9139 : FifthStrict.CornerKernel.rawCheck f9139 t9139 c9139.box = true := check_of_batch batchCheckOK 9 rfl
theorem area9139 : StrictCut c9139 := physical c9139 f9139 t9139 check9139
theorem check9142 : FifthStrict.CornerKernel.rawCheck f9142 t9142 c9142.box = true := check_of_batch batchCheckOK 10 rfl
theorem area9142 : StrictCut c9142 := physical c9142 f9142 t9142 check9142
theorem check9143 : FifthStrict.CornerKernel.rawCheck f9143 t9143 c9143.box = true := check_of_batch batchCheckOK 11 rfl
theorem area9143 : StrictCut c9143 := physical c9143 f9143 t9143 check9143
theorem check9145 : FifthStrict.CornerKernel.rawCheck f9145 t9145 c9145.box = true := check_of_batch batchCheckOK 12 rfl
theorem area9145 : StrictCut c9145 := physical c9145 f9145 t9145 check9145
theorem check9167 : FifthStrict.CornerKernel.rawCheck f9167 t9167 c9167.box = true := check_of_batch batchCheckOK 13 rfl
theorem area9167 : StrictCut c9167 := physical c9167 f9167 t9167 check9167
theorem check9169 : FifthStrict.CornerKernel.rawCheck f9169 t9169 c9169.box = true := check_of_batch batchCheckOK 14 rfl
theorem area9169 : StrictCut c9169 := physical c9169 f9169 t9169 check9169
theorem check9170 : FifthStrict.CornerKernel.rawCheck f9170 t9170 c9170.box = true := check_of_batch batchCheckOK 15 rfl
theorem area9170 : StrictCut c9170 := physical c9170 f9170 t9170 check9170
theorem check9171 : FifthStrict.CornerKernel.rawCheck f9171 t9171 c9171.box = true := check_of_batch batchCheckOK 16 rfl
theorem area9171 : StrictCut c9171 := physical c9171 f9171 t9171 check9171
theorem check9172 : FifthStrict.CornerKernel.rawCheck f9172 t9172 c9172.box = true := check_of_batch batchCheckOK 17 rfl
theorem area9172 : StrictCut c9172 := physical c9172 f9172 t9172 check9172
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9111
  · exact area9113
  · exact area9116
  · exact area9123
  · exact area9124
  · exact area9129
  · exact area9132
  · exact area9133
  · exact area9138
  · exact area9139
  · exact area9142
  · exact area9143
  · exact area9145
  · exact area9167
  · exact area9169
  · exact area9170
  · exact area9171
  · exact area9172
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0245
