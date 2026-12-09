import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0554
def c30560 : Cut := ⟨30560,[(60131020892241743,61310060517579817),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f30560 : AnnotatedLeaf := [⟨⟨3408655230581001,[0, 9, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨48089879831150301,[2, 10, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19509343473860083,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1049715502336549,[0, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t30560 : CornerProof.Search := .done
def c30561 : Cut := ⟨30561,[(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(3537118876014220,4421398595017775),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]⟩
def f30561 : AnnotatedLeaf := [⟨⟨56037537521801355,[0, 2, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨479598844727413,[0, 2, 10, 3, 7, 12]⟩,.terminal⟩,⟨⟨15425248170998843,[0, 2, 10, 3, 4, 12]⟩,.terminal⟩,⟨⟨115209500400323,[0, 9, 8, 5, 10, 3, 7, 12]⟩,(.rotate 6 .terminal)⟩]
def t30561 : CornerProof.Search := .done
def c30565 : Cut := ⟨30565,[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-12521301118478901,-10763603109415486),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]⟩
def f30565 : AnnotatedLeaf := [⟨⟨11694850522834128,[0, 9, 8, 2, 5, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨22229141868438954,[0, 9, 2, 5, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16180546071871615,[0, 9, 5, 10, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21953055574783237,[0, 2, 5, 10, 1, 11, 7, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩]
def t30565 : CornerProof.Search := .done
def c30569 : Cut := ⟨30569,[(61310060517579817,63668139768255964),(148558992792597245,162707468296654125),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f30569 : AnnotatedLeaf := [⟨⟨9759548486808137,[4, 8, 5, 10, 1, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12067994072203293,[4, 8, 5, 1, 11]⟩,.terminal⟩,⟨⟨8461773996420080,[8, 10, 1, 4, 7]⟩,.terminal⟩,⟨⟨41768277482496425,[2, 10, 1, 11, 6, 4, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t30569 : CornerProof.Search := .done
def c30579 : Cut := ⟨30579,[(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-11839963420357035,-9687242798473938),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]⟩
def f30579 : AnnotatedLeaf := [⟨⟨12338559745349389,[0, 9, 8, 5, 3, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5261366581702977,[0, 9, 8, 5, 10, 3, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4784823483365929,[0, 9, 2, 10, 1, 11, 7]⟩,.terminal⟩,⟨⟨49672844227509640,[0, 9, 5, 10, 1, 11, 7, 12]⟩,(.rotate 5 .terminal)⟩]
def t30579 : CornerProof.Search := .done
def c30580 : Cut := ⟨30580,[(62489100142917890,63668139768255964),(155633230544625685,159170349420639905),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-12378143575827809,-11839963420357035),(-19037877553598949,-16318180760227671),(-15965133137086962,-13992684042240132),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]⟩
def f30580 : AnnotatedLeaf := [⟨⟨37735809284035539,[4, 9, 2, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4162462476005910,[4, 9, 8, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨18555734859629213,[4, 9, 8, 5, 1, 11, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11603587418257272,[4, 9, 7, 8, 10, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t30580 : CornerProof.Search := .done
def c30581 : Cut := ⟨30581,[(63668139768255964,64257659580925000),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16998104958570488,17338067057741898),(-6458161865649292,-5950552865025048),(5099431487571146,5439393586742556),(-9687242798473938,-9149062643003164),(3399620991714097,4079545190056917),(-2152720621883098,-1614540466412324)]⟩
def f30581 : AnnotatedLeaf := [⟨⟨8200287788095257,[0, 8, 5, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨2891364280500082,[0, 9, 5, 10, 1, 11, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨33938610969667323,[0, 9, 8, 5, 10, 1, 11, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨27027330999665272,[0, 9, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t30581 : CornerProof.Search := .done
def c30587 : Cut := ⟨30587,[(63668139768255964,64847179393594037),(90196531338362613,91965090776369723),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]⟩
def f30587 : AnnotatedLeaf := [⟨⟨28576739786775548,[0, 9, 8, 5, 10, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25518651092257341,[0, 9, 8, 2, 10, 3, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨7338206810069246,[0, 9, 8, 5, 3, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10623996348825800,[0, 9, 2, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩]
def t30587 : CornerProof.Search := .done
def c30589 : Cut := ⟨30589,[(63668139768255964,66026219018932111),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f30589 : AnnotatedLeaf := [⟨⟨23047095265432490,[0, 8, 5, 1, 3, 7, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25785710489149435,[0, 9, 2, 10, 1, 11, 7, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩,⟨⟨417732499911725,[0, 9, 8, 5, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22807055783434285,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t30589 : CornerProof.Search := .done
def c30595 : Cut := ⟨30595,[(63668139768255964,66026219018932111),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7534522176590841),(6119317785085375,6799241983428195),(-10763603109415486,-9687242798473938),(2549715743785573,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f30595 : AnnotatedLeaf := [⟨⟨6797268440811156,[0, 9, 2, 10, 1, 7]⟩,.terminal⟩,⟨⟨9853167019872073,[0, 9, 8, 5, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15953878693600838,[0, 9, 2, 10, 1, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨39453279883643868,[0, 9, 8, 5, 1, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def t30595 : CornerProof.Search := .done
def c30596 : Cut := ⟨30596,[(66026219018932111,68384298269608258),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f30596 : AnnotatedLeaf := [⟨⟨21636597428800701,[0, 9, 2, 5, 10, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14989866027700923,[0, 8, 5, 3, 1, 7, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1348115871137992,[0, 2, 5, 10, 11, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨34083014710288318,[0, 9, 2, 5, 3, 1, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) .terminal)⟩]
def t30596 : CornerProof.Search := .done
def c30598 : Cut := ⟨30598,[(66026219018932111,68384298269608258),(85775132743344838,86659412462348393),(3537118876014220,10611356628042660),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f30598 : AnnotatedLeaf := [⟨⟨12715166539518370,[0, 9, 2, 10, 11, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨8841408070356024,[2, 10, 3, 1, 7, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨17414076334672541,[0, 8, 5, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨33086943093380999,[0, 9, 8, 5, 3, 1, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t30598 : CornerProof.Search := .done
def c30606 : Cut := ⟨30606,[(70742377520284405,75458536021636699),(85775132743344838,86659412462348393),(3537118876014220,10611356628042660),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f30606 : AnnotatedLeaf := [⟨⟨14136973912060908,[2, 10, 11, 7, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨10828319558658742,[0, 9, 8, 2, 10, 1, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨35327998833805871,[0, 8, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11764301733402412,[0, 9, 8, 5, 1, 7]⟩,(.rotate 4 .terminal)⟩]
def t30606 : CornerProof.Search := .done
def c30625 : Cut := ⟨30625,[(0,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f30625 : AnnotatedLeaf := [⟨⟨33444324548814906,[9, 8, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9439019384431854,[9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9702808977871195,[9, 8, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19471441126809980,[9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t30625 : CornerProof.Search := .done
def c30638 : Cut := ⟨30638,[(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-19037877553598949,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]⟩
def f30638 : AnnotatedLeaf := [⟨⟨908370137026288,[4, 9, 2, 10, 1, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1281634311181136,[2, 1, 6, 4, 7, 9]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨38076020028989599,[4, 9, 2, 5, 10, 1, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨31791569560730912,[2, 10, 1, 4, 7, 9]⟩,(.rotate 2 .terminal)⟩]
def t30638 : CornerProof.Search := .done
def c30644 : Cut := ⟨30644,[(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,13310932012952547),(-16318180760227671,-10878787173485114),(9259837502893609,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]⟩
def f30644 : AnnotatedLeaf := [⟨⟨7549974351171521,[9, 0, 8, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3380358141344713,[4, 7, 9, 0, 1, 11, 6]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4852622113308246,[9, 0, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨56274639432103455,[4, 7, 12, 9, 0, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t30644 : CornerProof.Search := .done
def c30647 : Cut := ⟨30647,[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-27196967933712784,-24477271140341506),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(1326098240934139,8610882487532388),(-10878787173485114,0),(4305441243766194,6458161865649291)]⟩
def f30647 : AnnotatedLeaf := [⟨⟨14026688295070317,[2, 8, 1, 11, 6, 4, 7]⟩,(.cut 4 6 true (.side 4 true) .terminal (.cut 0 2 true (.side 2 true) .terminal .terminal))⟩,⟨⟨4656104044118519,[2, 8, 5, 1, 4, 9]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨28294295174785222,[4, 9, 2, 3, 1, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25080506523953876,[2, 5, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t30647 : CornerProof.Search := .done
def c30655 : Cut := ⟨30655,[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,21222713256085320),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]⟩
def f30655 : AnnotatedLeaf := [⟨⟨21092033691074107,[9, 2, 10, 1, 6, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13414621593736432,[9, 8, 5, 1, 4, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12806898582202059,[9, 2, 1, 11, 6, 4, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24744040170915336,[9, 2, 5, 1, 6, 4, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t30655 : CornerProof.Search := .done
def cuts : List Cut := [c30560,c30561,c30565,c30569,c30579,c30580,c30581,c30587,c30589,c30595,c30596,c30598,c30606,c30625,c30638,c30644,c30647,c30655]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30560,t30560,c30560.box),(f30561,t30561,c30561.box),(f30565,t30565,c30565.box),(f30569,t30569,c30569.box),(f30579,t30579,c30579.box),(f30580,t30580,c30580.box),(f30581,t30581,c30581.box),(f30587,t30587,c30587.box),(f30589,t30589,c30589.box),(f30595,t30595,c30595.box),(f30596,t30596,c30596.box),(f30598,t30598,c30598.box),(f30606,t30606,c30606.box),(f30625,t30625,c30625.box),(f30638,t30638,c30638.box),(f30644,t30644,c30644.box),(f30647,t30647,c30647.box),(f30655,t30655,c30655.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30560 : FifthStrict.CornerKernel.rawCheck f30560 t30560 c30560.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30560 : StrictCut c30560 := physical c30560 f30560 t30560 check30560
theorem check30561 : FifthStrict.CornerKernel.rawCheck f30561 t30561 c30561.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30561 : StrictCut c30561 := physical c30561 f30561 t30561 check30561
theorem check30565 : FifthStrict.CornerKernel.rawCheck f30565 t30565 c30565.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30565 : StrictCut c30565 := physical c30565 f30565 t30565 check30565
theorem check30569 : FifthStrict.CornerKernel.rawCheck f30569 t30569 c30569.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30569 : StrictCut c30569 := physical c30569 f30569 t30569 check30569
theorem check30579 : FifthStrict.CornerKernel.rawCheck f30579 t30579 c30579.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30579 : StrictCut c30579 := physical c30579 f30579 t30579 check30579
theorem check30580 : FifthStrict.CornerKernel.rawCheck f30580 t30580 c30580.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30580 : StrictCut c30580 := physical c30580 f30580 t30580 check30580
theorem check30581 : FifthStrict.CornerKernel.rawCheck f30581 t30581 c30581.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30581 : StrictCut c30581 := physical c30581 f30581 t30581 check30581
theorem check30587 : FifthStrict.CornerKernel.rawCheck f30587 t30587 c30587.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30587 : StrictCut c30587 := physical c30587 f30587 t30587 check30587
theorem check30589 : FifthStrict.CornerKernel.rawCheck f30589 t30589 c30589.box = true := check_of_batch batchCheckOK 8 rfl
theorem area30589 : StrictCut c30589 := physical c30589 f30589 t30589 check30589
theorem check30595 : FifthStrict.CornerKernel.rawCheck f30595 t30595 c30595.box = true := check_of_batch batchCheckOK 9 rfl
theorem area30595 : StrictCut c30595 := physical c30595 f30595 t30595 check30595
theorem check30596 : FifthStrict.CornerKernel.rawCheck f30596 t30596 c30596.box = true := check_of_batch batchCheckOK 10 rfl
theorem area30596 : StrictCut c30596 := physical c30596 f30596 t30596 check30596
theorem check30598 : FifthStrict.CornerKernel.rawCheck f30598 t30598 c30598.box = true := check_of_batch batchCheckOK 11 rfl
theorem area30598 : StrictCut c30598 := physical c30598 f30598 t30598 check30598
theorem check30606 : FifthStrict.CornerKernel.rawCheck f30606 t30606 c30606.box = true := check_of_batch batchCheckOK 12 rfl
theorem area30606 : StrictCut c30606 := physical c30606 f30606 t30606 check30606
theorem check30625 : FifthStrict.CornerKernel.rawCheck f30625 t30625 c30625.box = true := check_of_batch batchCheckOK 13 rfl
theorem area30625 : StrictCut c30625 := physical c30625 f30625 t30625 check30625
theorem check30638 : FifthStrict.CornerKernel.rawCheck f30638 t30638 c30638.box = true := check_of_batch batchCheckOK 14 rfl
theorem area30638 : StrictCut c30638 := physical c30638 f30638 t30638 check30638
theorem check30644 : FifthStrict.CornerKernel.rawCheck f30644 t30644 c30644.box = true := check_of_batch batchCheckOK 15 rfl
theorem area30644 : StrictCut c30644 := physical c30644 f30644 t30644 check30644
theorem check30647 : FifthStrict.CornerKernel.rawCheck f30647 t30647 c30647.box = true := check_of_batch batchCheckOK 16 rfl
theorem area30647 : StrictCut c30647 := physical c30647 f30647 t30647 check30647
theorem check30655 : FifthStrict.CornerKernel.rawCheck f30655 t30655 c30655.box = true := check_of_batch batchCheckOK 17 rfl
theorem area30655 : StrictCut c30655 := physical c30655 f30655 t30655 check30655
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30560
  · exact area30561
  · exact area30565
  · exact area30569
  · exact area30579
  · exact area30580
  · exact area30581
  · exact area30587
  · exact area30589
  · exact area30595
  · exact area30596
  · exact area30598
  · exact area30606
  · exact area30625
  · exact area30638
  · exact area30644
  · exact area30647
  · exact area30655
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0554
