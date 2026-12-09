import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0266
def c11702 : Cut := ⟨11702,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f11702 : AnnotatedLeaf := [⟨⟨9305235948865325,[2, 10, 1, 8, 5, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨17943786318722862,[0, 6, 2, 7, 10, 11, 1, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨44808571770339747,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t11702 : CornerProof.Search := .done
def c11708 : Cut := ⟨11708,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-1359848396685640,-679924198342820),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f11708 : AnnotatedLeaf := [⟨⟨2412944300902493,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25906550956021562,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨43738098781003880,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t11708 : CornerProof.Search := .done
def c11711 : Cut := ⟨11711,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f11711 : AnnotatedLeaf := [⟨⟨21850650636785859,[0, 9, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨27958431370561815,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22248512030580260,[0, 9, 6, 2, 7, 1, 3, 8, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t11711 : CornerProof.Search := .done
def c11723 : Cut := ⟨11723,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f11723 : AnnotatedLeaf := [⟨⟨19881846431218250,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26338644895130749,[0, 9, 6, 2, 7, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25837102711578936,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11723 : CornerProof.Search := .done
def c11726 : Cut := ⟨11726,[(73100456770960552,75458536021636699),(345311230270888240,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9418152720738551,-9149062643003164),(-5439393586742557,-4079545190056918),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f11726 : AnnotatedLeaf := [⟨⟨2412944300902493,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25906550956021562,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨43738098781003880,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t11726 : CornerProof.Search := .done
def c11732 : Cut := ⟨11732,[(56593902016227524,58951981266903670),(84890853024341283,113187804032455044),(0,7074237752028440),(10878787173485113,19037877553598947),(-6458161865649292,-4305441243766195),(0,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f11732 : AnnotatedLeaf := [⟨⟨27124366881300621,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨22001547165036625,[0, 2, 10, 3, 4]⟩,.terminal⟩,⟨⟨22931679991590689,[0, 9, 2, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩]
def t11732 : CornerProof.Search := .done
def c11733 : Cut := ⟨11733,[(56593902016227524,58951981266903670),(84890853024341283,113187804032455044),(0,14148475504056880),(10878787173485113,21757574346970226),(-6458161865649292,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f11733 : AnnotatedLeaf := [⟨⟨44836198147490731,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22944295546924474,[0, 2, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4277100343512730,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t11733 : CornerProof.Search := .done
def c11737 : Cut := ⟨11737,[(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f11737 : AnnotatedLeaf := [⟨⟨19126523617544465,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21137220813259730,[0, 9, 8, 2, 10, 1, 3, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨31793849607123740,[2, 5, 10, 11, 4, 0, 8]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩]
def t11737 : CornerProof.Search := .done
def c11776 : Cut := ⟨11776,[(0,2358079250676146),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(9149062643003162,9687242798473936),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]⟩
def f11776 : AnnotatedLeaf := [⟨⟨13467386703719427,[4, 7, 12, 0, 9, 2, 8, 10, 1, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16082793028030138,[4, 7, 0, 9, 2, 3, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨42507414306178370,[7, 0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11776 : CornerProof.Search := .done
def c11782 : Cut := ⟨11782,[(0,2358079250676146),(124683440379501259,125567720098504814),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(9149062643003162,9687242798473936),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]⟩
def f11782 : AnnotatedLeaf := [⟨⟨2352915855145153,[9, 3, 10, 1, 11, 4, 7, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨54541488436425918,[4, 7, 12, 0, 9, 8, 5, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15163189746356863,[4, 7, 0, 9, 10, 1, 6]⟩,(.rotate 1 .terminal)⟩]
def t11782 : CornerProof.Search := .done
def c11812 : Cut := ⟨11812,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f11812 : AnnotatedLeaf := [⟨⟨31044766281654920,[7, 0, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨32100130234672915,[9, 2, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8912697521600100,[9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t11812 : CornerProof.Search := .done
def c11839 : Cut := ⟨11839,[(61310060517579817,62489100142917890),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def f11839 : AnnotatedLeaf := [⟨⟨3042552644898065,[0, 9, 7, 2, 8, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨20095665596137973,[0, 7, 2, 8, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨48919375796891897,[0, 9, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def t11839 : CornerProof.Search := .done
def c11844 : Cut := ⟨11844,[(61310060517579817,62489100142917890),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def f11844 : AnnotatedLeaf := [⟨⟨3042552644898065,[0, 9, 7, 2, 8, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨20095665596137973,[0, 7, 2, 8, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨48919375796891897,[0, 9, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def t11844 : CornerProof.Search := .done
def c11847 : Cut := ⟨11847,[(61310060517579817,62489100142917890),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]⟩
def f11847 : AnnotatedLeaf := [⟨⟨43437843765227338,[0, 9, 7, 2, 10, 3, 1, 11, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15494648800866459,[0, 7, 2, 10, 3, 1, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13125101471834137,[0, 9, 7, 8, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11847 : CornerProof.Search := .done
def c11848 : Cut := ⟨11848,[(61310060517579817,62489100142917890),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]⟩
def f11848 : AnnotatedLeaf := [⟨⟨44887912657752653,[0, 9, 7, 2, 8, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25528232590536564,[0, 9, 2, 10, 3, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1641448789638718,[0, 9, 2, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11848 : CornerProof.Search := .done
def c11849 : Cut := ⟨11849,[(61310060517579817,62489100142917890),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]⟩
def f11849 : AnnotatedLeaf := [⟨⟨44887912657752653,[0, 9, 7, 2, 8, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25528232590536564,[0, 9, 2, 10, 3, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1641448789638718,[0, 9, 2, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11849 : CornerProof.Search := .done
def c11850 : Cut := ⟨11850,[(61310060517579817,62489100142917890),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]⟩
def f11850 : AnnotatedLeaf := [⟨⟨44887912657752653,[0, 9, 7, 2, 8, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25528232590536564,[0, 9, 2, 10, 3, 1, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1641448789638718,[0, 9, 2, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11850 : CornerProof.Search := .done
def c11852 : Cut := ⟨11852,[(0,589519812669036),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8341792409797000,8476337448664694),(12238635570170752,13598483966856391),(9687242798473936,10225422953944710),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]⟩
def f11852 : AnnotatedLeaf := [⟨⟨16049429425241855,[0, 9, 2, 10, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9932723493753173,[0, 8, 10, 3, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨46075441118932907,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 8 true) (.cut 0 4 true (.side 8 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t11852 : CornerProof.Search := .done
def cuts : List Cut := [c11702,c11708,c11711,c11723,c11726,c11732,c11733,c11737,c11776,c11782,c11812,c11839,c11844,c11847,c11848,c11849,c11850,c11852]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11702,t11702,c11702.box),(f11708,t11708,c11708.box),(f11711,t11711,c11711.box),(f11723,t11723,c11723.box),(f11726,t11726,c11726.box),(f11732,t11732,c11732.box),(f11733,t11733,c11733.box),(f11737,t11737,c11737.box),(f11776,t11776,c11776.box),(f11782,t11782,c11782.box),(f11812,t11812,c11812.box),(f11839,t11839,c11839.box),(f11844,t11844,c11844.box),(f11847,t11847,c11847.box),(f11848,t11848,c11848.box),(f11849,t11849,c11849.box),(f11850,t11850,c11850.box),(f11852,t11852,c11852.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11702 : FifthStrict.CornerKernel.rawCheck f11702 t11702 c11702.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11702 : StrictCut c11702 := physical c11702 f11702 t11702 check11702
theorem check11708 : FifthStrict.CornerKernel.rawCheck f11708 t11708 c11708.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11708 : StrictCut c11708 := physical c11708 f11708 t11708 check11708
theorem check11711 : FifthStrict.CornerKernel.rawCheck f11711 t11711 c11711.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11711 : StrictCut c11711 := physical c11711 f11711 t11711 check11711
theorem check11723 : FifthStrict.CornerKernel.rawCheck f11723 t11723 c11723.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11723 : StrictCut c11723 := physical c11723 f11723 t11723 check11723
theorem check11726 : FifthStrict.CornerKernel.rawCheck f11726 t11726 c11726.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11726 : StrictCut c11726 := physical c11726 f11726 t11726 check11726
theorem check11732 : FifthStrict.CornerKernel.rawCheck f11732 t11732 c11732.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11732 : StrictCut c11732 := physical c11732 f11732 t11732 check11732
theorem check11733 : FifthStrict.CornerKernel.rawCheck f11733 t11733 c11733.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11733 : StrictCut c11733 := physical c11733 f11733 t11733 check11733
theorem check11737 : FifthStrict.CornerKernel.rawCheck f11737 t11737 c11737.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11737 : StrictCut c11737 := physical c11737 f11737 t11737 check11737
theorem check11776 : FifthStrict.CornerKernel.rawCheck f11776 t11776 c11776.box = true := check_of_batch batchCheckOK 8 rfl
theorem area11776 : StrictCut c11776 := physical c11776 f11776 t11776 check11776
theorem check11782 : FifthStrict.CornerKernel.rawCheck f11782 t11782 c11782.box = true := check_of_batch batchCheckOK 9 rfl
theorem area11782 : StrictCut c11782 := physical c11782 f11782 t11782 check11782
theorem check11812 : FifthStrict.CornerKernel.rawCheck f11812 t11812 c11812.box = true := check_of_batch batchCheckOK 10 rfl
theorem area11812 : StrictCut c11812 := physical c11812 f11812 t11812 check11812
theorem check11839 : FifthStrict.CornerKernel.rawCheck f11839 t11839 c11839.box = true := check_of_batch batchCheckOK 11 rfl
theorem area11839 : StrictCut c11839 := physical c11839 f11839 t11839 check11839
theorem check11844 : FifthStrict.CornerKernel.rawCheck f11844 t11844 c11844.box = true := check_of_batch batchCheckOK 12 rfl
theorem area11844 : StrictCut c11844 := physical c11844 f11844 t11844 check11844
theorem check11847 : FifthStrict.CornerKernel.rawCheck f11847 t11847 c11847.box = true := check_of_batch batchCheckOK 13 rfl
theorem area11847 : StrictCut c11847 := physical c11847 f11847 t11847 check11847
theorem check11848 : FifthStrict.CornerKernel.rawCheck f11848 t11848 c11848.box = true := check_of_batch batchCheckOK 14 rfl
theorem area11848 : StrictCut c11848 := physical c11848 f11848 t11848 check11848
theorem check11849 : FifthStrict.CornerKernel.rawCheck f11849 t11849 c11849.box = true := check_of_batch batchCheckOK 15 rfl
theorem area11849 : StrictCut c11849 := physical c11849 f11849 t11849 check11849
theorem check11850 : FifthStrict.CornerKernel.rawCheck f11850 t11850 c11850.box = true := check_of_batch batchCheckOK 16 rfl
theorem area11850 : StrictCut c11850 := physical c11850 f11850 t11850 check11850
theorem check11852 : FifthStrict.CornerKernel.rawCheck f11852 t11852 c11852.box = true := check_of_batch batchCheckOK 17 rfl
theorem area11852 : StrictCut c11852 := physical c11852 f11852 t11852 check11852
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11702
  · exact area11708
  · exact area11711
  · exact area11723
  · exact area11726
  · exact area11732
  · exact area11733
  · exact area11737
  · exact area11776
  · exact area11782
  · exact area11812
  · exact area11839
  · exact area11844
  · exact area11847
  · exact area11848
  · exact area11849
  · exact area11850
  · exact area11852
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0266
