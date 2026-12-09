import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0515
def c20928 : Cut := ⟨20928,[(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f20928 : AnnotatedLeaf := [⟨⟨11965812945092997,[0, 9, 2, 1, 11, 8, 4, 5]⟩,(.rotate 2 .terminal)⟩,⟨⟨22676461000707603,[0, 9, 6, 2, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7216149892680280,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨30199170199447053,[0, 9, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t20928 : CornerProof.Search := .done
def c20936 : Cut := ⟨20936,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-12916323731298583,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195)]⟩
def f20936 : AnnotatedLeaf := [⟨⟨18161882894482271,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨31221300541576410,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9463204065279784,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13211206536589469,[0, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t20936 : CornerProof.Search := .done
def c20940 : Cut := ⟨20940,[(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(0,7074237752028440),(3399620991714097,4079545190056917),(-8610882487532389,-8072702332061615),(-1359848396685640,-679924198342820),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f20940 : AnnotatedLeaf := [⟨⟨23016950498416976,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8052854644244619,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨19739589464377444,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21248199430888896,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t20940 : CornerProof.Search := .done
def c20965 : Cut := ⟨20965,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(13598483966856391,16318180760227669),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-38229435940882)]⟩
def f20965 : AnnotatedLeaf := [⟨⟨21681352184284876,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10304198117186824,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22377222025626747,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17694821710829486,[0, 6, 2, 7, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t20965 : CornerProof.Search := .done
def c20967 : Cut := ⟨20967,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-1076360310941549)]⟩
def f20967 : AnnotatedLeaf := [⟨⟨27531308108404553,[0, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12946096488003173,[0, 2, 7, 10, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨11930253675356784,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19649935766163424,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t20967 : CornerProof.Search := .done
def c20986 : Cut := ⟨20986,[(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(11558711371827932,11898673470999342),(-10763603109415486,-9687242798473938),(4079545190056917,4759469388399736),(-12916323731298583,-10763603109415486),(1359848396685639,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f20986 : AnnotatedLeaf := [⟨⟨3337809569879388,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18581683645351716,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4135105518063929,[0, 6, 2, 10, 1, 11, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨46002995304632902,[0, 9, 6, 2, 10, 1, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t20986 : CornerProof.Search := .done
def c20995 : Cut := ⟨20995,[(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(0,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
def f20995 : AnnotatedLeaf := [⟨⟨15583223117301513,[9, 5, 10, 1, 4]⟩,.terminal⟩,⟨⟨16249786558020843,[9, 5, 10, 1, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10790579228047291,[4, 12, 0, 5, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨29434005134558287,[0, 1, 6, 4, 7, 12]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩]
def t20995 : CornerProof.Search := .done
def c21011 : Cut := ⟨21011,[(58362461454234633,58951981266903670),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]⟩
def f21011 : AnnotatedLeaf := [⟨⟨4904973041145684,[0, 9, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4748744106664695,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨42707701602048630,[0, 9, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨19696175288068926,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t21011 : CornerProof.Search := .done
def c21012 : Cut := ⟨21012,[(58362461454234633,58951981266903670),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
def f21012 : AnnotatedLeaf := [⟨⟨4924158298595715,[0, 8, 5, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27149116935470392,[0, 8, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6150052672799960,[0, 9, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨33834266131061867,[0, 9, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t21012 : CornerProof.Search := .done
def c21013 : Cut := ⟨21013,[(58362461454234633,58951981266903670),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]⟩
def f21013 : AnnotatedLeaf := [⟨⟨4904973041145684,[0, 9, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4748744106664695,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨42707701602048630,[0, 9, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨19696175288068926,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t21013 : CornerProof.Search := .done
def c21014 : Cut := ⟨21014,[(58362461454234633,58951981266903670),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
def f21014 : AnnotatedLeaf := [⟨⟨4924158298595715,[0, 8, 5, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27149116935470392,[0, 8, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6150052672799960,[0, 9, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨33834266131061867,[0, 9, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t21014 : CornerProof.Search := .done
def c21026 : Cut := ⟨21026,[(63668139768255964,66026219018932111),(21222713256085320,28296951008113761),(7074237752028440,8842797190035550),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12132474017594599,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f21026 : AnnotatedLeaf := [⟨⟨17722776742666877,[2, 1, 11, 7, 4, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3892593455678973,[5, 6, 10, 1, 11, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31545628097403827,[4, 0, 9, 5, 6, 10, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18896595742178257,[5, 6, 10, 1, 11, 7, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t21026 : CornerProof.Search := .done
def c21050 : Cut := ⟨21050,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def f21050 : AnnotatedLeaf := [⟨⟨31197078381340560,[0, 9, 2, 5, 10, 1, 3, 7, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14539316841721930,[0, 9, 2, 5, 1, 3, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5981146718013701,[0, 5, 1, 3, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20340052096851743,[0, 2, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t21050 : CornerProof.Search := .done
def c21052 : Cut := ⟨21052,[(58362461454234633,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f21052 : AnnotatedLeaf := [⟨⟨35686936517099772,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨995535830720531,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨6636370174231840,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28738751515875791,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t21052 : CornerProof.Search := .done
def c21055 : Cut := ⟨21055,[(61310060517579817,63668139768255964),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-2421810699618486,-2152720621883098)]⟩
def f21055 : AnnotatedLeaf := [⟨⟨2853627718540155,[0, 9, 8, 5, 10, 3, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨30523937492246947,[0, 8, 5, 10, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨36719636338831226,[5, 1, 7, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1960392488309605,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t21055 : CornerProof.Search := .done
def c21057 : Cut := ⟨21057,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(4759469388399736,5099431487571146),(-10763603109415486,-9687242798473938),(2719696793371278,3059658892542687),(-2152720621883098,-1076360310941549)]⟩
def f21057 : AnnotatedLeaf := [⟨⟨205378554732280,[0, 8, 5, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨210663402799495,[0, 9, 2, 10, 1, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨51712822868897877,[0, 8, 5, 10, 1, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨19928729211498282,[0, 9, 5, 10, 1, 7, 12]⟩,(.rotate 5 .terminal)⟩]
def t21057 : CornerProof.Search := .done
def c21059 : Cut := ⟨21059,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5099431487571146,5439393586742556),(-10763603109415486,-9687242798473938),(3059658892542687,3399620991714097),(-2152720621883098,-1076360310941549)]⟩
def f21059 : AnnotatedLeaf := [⟨⟨205378554732280,[0, 8, 5, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨210663402799495,[0, 9, 2, 10, 1, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨51712822868897877,[0, 8, 5, 10, 1, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨19928729211498282,[0, 9, 5, 10, 1, 7, 12]⟩,(.rotate 5 .terminal)⟩]
def t21059 : CornerProof.Search := .done
def c21071 : Cut := ⟨21071,[(61310060517579817,63668139768255964),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(14958332363542030,15638256561884849),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f21071 : AnnotatedLeaf := [⟨⟨28325073955854472,[0, 8, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨6658557781663658,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19997280391024001,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17076681909385803,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t21071 : CornerProof.Search := .done
def cuts : List Cut := [c20928,c20936,c20940,c20965,c20967,c20986,c20995,c21011,c21012,c21013,c21014,c21026,c21050,c21052,c21055,c21057,c21059,c21071]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20928,t20928,c20928.box),(f20936,t20936,c20936.box),(f20940,t20940,c20940.box),(f20965,t20965,c20965.box),(f20967,t20967,c20967.box),(f20986,t20986,c20986.box),(f20995,t20995,c20995.box),(f21011,t21011,c21011.box),(f21012,t21012,c21012.box),(f21013,t21013,c21013.box),(f21014,t21014,c21014.box),(f21026,t21026,c21026.box),(f21050,t21050,c21050.box),(f21052,t21052,c21052.box),(f21055,t21055,c21055.box),(f21057,t21057,c21057.box),(f21059,t21059,c21059.box),(f21071,t21071,c21071.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20928 : FifthStrict.CornerKernel.rawCheck f20928 t20928 c20928.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20928 : StrictCut c20928 := physical c20928 f20928 t20928 check20928
theorem check20936 : FifthStrict.CornerKernel.rawCheck f20936 t20936 c20936.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20936 : StrictCut c20936 := physical c20936 f20936 t20936 check20936
theorem check20940 : FifthStrict.CornerKernel.rawCheck f20940 t20940 c20940.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20940 : StrictCut c20940 := physical c20940 f20940 t20940 check20940
theorem check20965 : FifthStrict.CornerKernel.rawCheck f20965 t20965 c20965.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20965 : StrictCut c20965 := physical c20965 f20965 t20965 check20965
theorem check20967 : FifthStrict.CornerKernel.rawCheck f20967 t20967 c20967.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20967 : StrictCut c20967 := physical c20967 f20967 t20967 check20967
theorem check20986 : FifthStrict.CornerKernel.rawCheck f20986 t20986 c20986.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20986 : StrictCut c20986 := physical c20986 f20986 t20986 check20986
theorem check20995 : FifthStrict.CornerKernel.rawCheck f20995 t20995 c20995.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20995 : StrictCut c20995 := physical c20995 f20995 t20995 check20995
theorem check21011 : FifthStrict.CornerKernel.rawCheck f21011 t21011 c21011.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21011 : StrictCut c21011 := physical c21011 f21011 t21011 check21011
theorem check21012 : FifthStrict.CornerKernel.rawCheck f21012 t21012 c21012.box = true := check_of_batch batchCheckOK 8 rfl
theorem area21012 : StrictCut c21012 := physical c21012 f21012 t21012 check21012
theorem check21013 : FifthStrict.CornerKernel.rawCheck f21013 t21013 c21013.box = true := check_of_batch batchCheckOK 9 rfl
theorem area21013 : StrictCut c21013 := physical c21013 f21013 t21013 check21013
theorem check21014 : FifthStrict.CornerKernel.rawCheck f21014 t21014 c21014.box = true := check_of_batch batchCheckOK 10 rfl
theorem area21014 : StrictCut c21014 := physical c21014 f21014 t21014 check21014
theorem check21026 : FifthStrict.CornerKernel.rawCheck f21026 t21026 c21026.box = true := check_of_batch batchCheckOK 11 rfl
theorem area21026 : StrictCut c21026 := physical c21026 f21026 t21026 check21026
theorem check21050 : FifthStrict.CornerKernel.rawCheck f21050 t21050 c21050.box = true := check_of_batch batchCheckOK 12 rfl
theorem area21050 : StrictCut c21050 := physical c21050 f21050 t21050 check21050
theorem check21052 : FifthStrict.CornerKernel.rawCheck f21052 t21052 c21052.box = true := check_of_batch batchCheckOK 13 rfl
theorem area21052 : StrictCut c21052 := physical c21052 f21052 t21052 check21052
theorem check21055 : FifthStrict.CornerKernel.rawCheck f21055 t21055 c21055.box = true := check_of_batch batchCheckOK 14 rfl
theorem area21055 : StrictCut c21055 := physical c21055 f21055 t21055 check21055
theorem check21057 : FifthStrict.CornerKernel.rawCheck f21057 t21057 c21057.box = true := check_of_batch batchCheckOK 15 rfl
theorem area21057 : StrictCut c21057 := physical c21057 f21057 t21057 check21057
theorem check21059 : FifthStrict.CornerKernel.rawCheck f21059 t21059 c21059.box = true := check_of_batch batchCheckOK 16 rfl
theorem area21059 : StrictCut c21059 := physical c21059 f21059 t21059 check21059
theorem check21071 : FifthStrict.CornerKernel.rawCheck f21071 t21071 c21071.box = true := check_of_batch batchCheckOK 17 rfl
theorem area21071 : StrictCut c21071 := physical c21071 f21071 t21071 check21071
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20928
  · exact area20936
  · exact area20940
  · exact area20965
  · exact area20967
  · exact area20986
  · exact area20995
  · exact area21011
  · exact area21012
  · exact area21013
  · exact area21014
  · exact area21026
  · exact area21050
  · exact area21052
  · exact area21055
  · exact area21057
  · exact area21059
  · exact area21071
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0515
