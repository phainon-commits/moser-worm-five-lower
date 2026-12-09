import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0486
def c16492 : Cut := ⟨16492,[(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,10611356628042660),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(5439393586742556,10878787173485113),(9149062643003162,9687242798473936),(0,5439393586742556),(0,4305441243766194)]⟩
def f16492 : AnnotatedLeaf := [⟨⟨17009937426996605,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨20249664872580082,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨14530380345497321,[0, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20267611392853927,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t16492 : CornerProof.Search := .done
def c16493 : Cut := ⟨16493,[(9432317002704587,11790396253380733),(157401789982632795,159170349420639905),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(12916323731298582,13992684042240130),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]⟩
def f16493 : AnnotatedLeaf := [⟨⟨7057735235355568,[0, 9, 2, 1, 3, 11, 6, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨32312592050693745,[0, 9, 2, 10, 3, 11, 6, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨14563408289482195,[0, 9, 8, 1, 3, 11, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨18123858462396426,[0, 8, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t16493 : CornerProof.Search := .done
def c16495 : Cut := ⟨16495,[(56593902016227524,58951981266903670),(206921454246831877,208690013684838987),(0,3537118876014220),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f16495 : AnnotatedLeaf := [⟨⟨4147856257579234,[0, 7, 2, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨42590762604626100,[0, 2, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨13376253807214997,[0, 9, 2, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨11942721368507603,[0, 9, 8, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t16495 : CornerProof.Search := .done
def c16496 : Cut := ⟨16496,[(56593902016227524,58951981266903670),(206921454246831877,208690013684838987),(0,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f16496 : AnnotatedLeaf := [⟨⟨4147856257579234,[0, 7, 2, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨42590762604626100,[0, 2, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨13376253807214997,[0, 9, 2, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨11942721368507603,[0, 9, 8, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t16496 : CornerProof.Search := .done
def c16522 : Cut := ⟨16522,[(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]⟩
def f16522 : AnnotatedLeaf := [⟨⟨15879833086647119,[0, 7, 8, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2544206503872209,[0, 2, 10, 1, 11, 3, 6, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨29159843744846110,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24473710702562496,[0, 9, 7, 8, 1, 11, 3, 6, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 0 2 true (.side 8 true) .terminal .terminal) .terminal)⟩]
def t16522 : CornerProof.Search := .done
def c16533 : Cut := ⟨16533,[(66026219018932111,70742377520284405),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]⟩
def f16533 : AnnotatedLeaf := [⟨⟨15879833086647119,[0, 7, 8, 10, 1, 11, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨2544206503872209,[0, 2, 10, 1, 11, 3, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29159843744846110,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24473710702562496,[0, 9, 7, 8, 1, 11, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩]
def t16533 : CornerProof.Search := .done
def c16541 : Cut := ⟨16541,[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-2152720621883098,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-1076360310941549),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f16541 : AnnotatedLeaf := [⟨⟨6865400697482000,[4, 0, 9, 6, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨26249855842237446,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18676018674477706,[2, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20266318823730782,[4, 12, 0, 9, 6, 2, 1, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t16541 : CornerProof.Search := .done
def c16542 : Cut := ⟨16542,[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f16542 : AnnotatedLeaf := [⟨⟨27042490458311199,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨625557554914693,[4, 0, 9, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22810630390119411,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21578915634582632,[5, 12, 0, 9, 6, 2, 1, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t16542 : CornerProof.Search := .done
def c16548 : Cut := ⟨16548,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-538180155470775,0)]⟩
def f16548 : AnnotatedLeaf := [⟨⟨3423728598389825,[2, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21663835415519820,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23242090415763216,[2, 7, 1, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23727939608255073,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t16548 : CornerProof.Search := .done
def c16549 : Cut := ⟨16549,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]⟩
def f16549 : AnnotatedLeaf := [⟨⟨3423728598389825,[2, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21663835415519820,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23242090415763216,[2, 7, 1, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23727939608255073,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t16549 : CornerProof.Search := .done
def c16568 : Cut := ⟨16568,[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-2719696793371279,0),(-4305441243766195,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f16568 : AnnotatedLeaf := [⟨⟨18266520537030913,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6963338273956407,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20797064056382404,[0, 9, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26030671170558209,[0, 9, 2, 7, 1, 11, 5]⟩,.terminal⟩]
def t16568 : CornerProof.Search := .done
def c16587 : Cut := ⟨16587,[(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f16587 : AnnotatedLeaf := [⟨⟨25003377253297689,[0, 2, 10, 1, 5, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11281356954589140,[0, 2, 10, 1, 11, 5, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25755313451235809,[7, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨10017546378805296,[0, 7, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t16587 : CornerProof.Search := .done
def c16598 : Cut := ⟨16598,[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,-538180155470775)]⟩
def f16598 : AnnotatedLeaf := [⟨⟨35320972390425640,[0, 9, 6, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨3175892628591865,[0, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10104834137976674,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23455894880933755,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t16598 : CornerProof.Search := .done
def c16600 : Cut := ⟨16600,[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,-538180155470775)]⟩
def f16600 : AnnotatedLeaf := [⟨⟨5601591844215012,[2, 7, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6293905283003141,[2, 7, 10, 1, 4, 12, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨6317838059941335,[2, 10, 1, 11, 3, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨53844258850768446,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t16600 : CornerProof.Search := .done
def c16601 : Cut := ⟨16601,[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4491161766063609),(-1359848396685640,0),(-1076360310941549,-538180155470775)]⟩
def f16601 : AnnotatedLeaf := [⟨⟨9419814224741876,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨1781560313674638,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29401202601631188,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨31455016897880232,[2, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t16601 : CornerProof.Search := .done
def c16603 : Cut := ⟨16603,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(0,679924198342819),(-3229080932824647,-2152720621883098),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f16603 : AnnotatedLeaf := [⟨⟨31770109552455748,[0, 9, 6, 2, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5566406697507044,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8740083410967056,[0, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25980994376998086,[0, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t16603 : CornerProof.Search := .done
def c16609 : Cut := ⟨16609,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,-538180155470775)]⟩
def f16609 : AnnotatedLeaf := [⟨⟨7500093058159517,[0, 9, 6, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨4720865811416211,[0, 9, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨27416008175723712,[0, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨32420626992628494,[0, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t16609 : CornerProof.Search := .done
def c16617 : Cut := ⟨16617,[(60720540704910780,61015300611245298),(327183496031315362,328952055469322472),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5662795907266165),(-1359848396685640,0),(-1076360310941549,-538180155470775)]⟩
def f16617 : AnnotatedLeaf := [⟨⟨9419814224741876,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨1781560313674638,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29401202601631188,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨31455016897880232,[2, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t16617 : CornerProof.Search := .done
def cuts : List Cut := [c16492,c16493,c16495,c16496,c16522,c16533,c16541,c16542,c16548,c16549,c16568,c16587,c16598,c16600,c16601,c16603,c16609,c16617]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16492,t16492,c16492.box),(f16493,t16493,c16493.box),(f16495,t16495,c16495.box),(f16496,t16496,c16496.box),(f16522,t16522,c16522.box),(f16533,t16533,c16533.box),(f16541,t16541,c16541.box),(f16542,t16542,c16542.box),(f16548,t16548,c16548.box),(f16549,t16549,c16549.box),(f16568,t16568,c16568.box),(f16587,t16587,c16587.box),(f16598,t16598,c16598.box),(f16600,t16600,c16600.box),(f16601,t16601,c16601.box),(f16603,t16603,c16603.box),(f16609,t16609,c16609.box),(f16617,t16617,c16617.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16492 : FifthStrict.CornerKernel.rawCheck f16492 t16492 c16492.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16492 : StrictCut c16492 := physical c16492 f16492 t16492 check16492
theorem check16493 : FifthStrict.CornerKernel.rawCheck f16493 t16493 c16493.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16493 : StrictCut c16493 := physical c16493 f16493 t16493 check16493
theorem check16495 : FifthStrict.CornerKernel.rawCheck f16495 t16495 c16495.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16495 : StrictCut c16495 := physical c16495 f16495 t16495 check16495
theorem check16496 : FifthStrict.CornerKernel.rawCheck f16496 t16496 c16496.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16496 : StrictCut c16496 := physical c16496 f16496 t16496 check16496
theorem check16522 : FifthStrict.CornerKernel.rawCheck f16522 t16522 c16522.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16522 : StrictCut c16522 := physical c16522 f16522 t16522 check16522
theorem check16533 : FifthStrict.CornerKernel.rawCheck f16533 t16533 c16533.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16533 : StrictCut c16533 := physical c16533 f16533 t16533 check16533
theorem check16541 : FifthStrict.CornerKernel.rawCheck f16541 t16541 c16541.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16541 : StrictCut c16541 := physical c16541 f16541 t16541 check16541
theorem check16542 : FifthStrict.CornerKernel.rawCheck f16542 t16542 c16542.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16542 : StrictCut c16542 := physical c16542 f16542 t16542 check16542
theorem check16548 : FifthStrict.CornerKernel.rawCheck f16548 t16548 c16548.box = true := check_of_batch batchCheckOK 8 rfl
theorem area16548 : StrictCut c16548 := physical c16548 f16548 t16548 check16548
theorem check16549 : FifthStrict.CornerKernel.rawCheck f16549 t16549 c16549.box = true := check_of_batch batchCheckOK 9 rfl
theorem area16549 : StrictCut c16549 := physical c16549 f16549 t16549 check16549
theorem check16568 : FifthStrict.CornerKernel.rawCheck f16568 t16568 c16568.box = true := check_of_batch batchCheckOK 10 rfl
theorem area16568 : StrictCut c16568 := physical c16568 f16568 t16568 check16568
theorem check16587 : FifthStrict.CornerKernel.rawCheck f16587 t16587 c16587.box = true := check_of_batch batchCheckOK 11 rfl
theorem area16587 : StrictCut c16587 := physical c16587 f16587 t16587 check16587
theorem check16598 : FifthStrict.CornerKernel.rawCheck f16598 t16598 c16598.box = true := check_of_batch batchCheckOK 12 rfl
theorem area16598 : StrictCut c16598 := physical c16598 f16598 t16598 check16598
theorem check16600 : FifthStrict.CornerKernel.rawCheck f16600 t16600 c16600.box = true := check_of_batch batchCheckOK 13 rfl
theorem area16600 : StrictCut c16600 := physical c16600 f16600 t16600 check16600
theorem check16601 : FifthStrict.CornerKernel.rawCheck f16601 t16601 c16601.box = true := check_of_batch batchCheckOK 14 rfl
theorem area16601 : StrictCut c16601 := physical c16601 f16601 t16601 check16601
theorem check16603 : FifthStrict.CornerKernel.rawCheck f16603 t16603 c16603.box = true := check_of_batch batchCheckOK 15 rfl
theorem area16603 : StrictCut c16603 := physical c16603 f16603 t16603 check16603
theorem check16609 : FifthStrict.CornerKernel.rawCheck f16609 t16609 c16609.box = true := check_of_batch batchCheckOK 16 rfl
theorem area16609 : StrictCut c16609 := physical c16609 f16609 t16609 check16609
theorem check16617 : FifthStrict.CornerKernel.rawCheck f16617 t16617 c16617.box = true := check_of_batch batchCheckOK 17 rfl
theorem area16617 : StrictCut c16617 := physical c16617 f16617 t16617 check16617
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16492
  · exact area16493
  · exact area16495
  · exact area16496
  · exact area16522
  · exact area16533
  · exact area16541
  · exact area16542
  · exact area16548
  · exact area16549
  · exact area16568
  · exact area16587
  · exact area16598
  · exact area16600
  · exact area16601
  · exact area16603
  · exact area16609
  · exact area16617
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0486
