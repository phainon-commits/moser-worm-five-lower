import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0646
def c17972 : Cut := ⟨17972,[(70742377520284405,75458536021636699),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(5439393586742556,6799241983428195),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f17972 : AnnotatedLeaf := [⟨⟨2502545036784895,[0, 9, 8, 5, 10, 1, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨7520292891438576,[0, 8, 5, 1, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20053451303189199,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27861926580421857,[0, 9, 8, 5, 10, 11, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14119378226093407,[0, 9, 5, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t17972 : CornerProof.Search := .done
def c18018 : Cut := ⟨18018,[(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-3229080932824647,0)]⟩
def f18018 : AnnotatedLeaf := [⟨⟨5635040253156438,[0, 2, 7, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨463138728058191,[0, 2, 7, 1, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨29098453527931103,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4934245420078057,[0, 6, 2, 7, 10, 11, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 0 2 true (.side 7 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨31926716108704145,[0, 9, 6, 2, 7, 11, 3, 8, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 1 5 true (.side 7 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t18018 : CornerProof.Search := .done
def c18060 : Cut := ⟨18060,[(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-5650891632443131,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-7265432098855454),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
def f18060 : AnnotatedLeaf := [⟨⟨6979530263855076,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3521101682537940,[2, 5, 1, 4, 12, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨23826905453461803,[0, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11368894825669424,[2, 5, 10, 3, 7, 12, 0, 9]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨26361161812403691,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t18060 : CornerProof.Search := .done
def c18062 : Cut := ⟨18062,[(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]⟩
def f18062 : AnnotatedLeaf := [⟨⟨12104182260620269,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11513710629732110,[2, 5, 1, 4, 12, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨5799093278734470,[2, 5, 10, 1, 4, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨29125678573381749,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13514929295459336,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t18062 : CornerProof.Search := .done
def c18063 : Cut := ⟨18063,[(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f18063 : AnnotatedLeaf := [⟨⟨2601520684425934,[2, 5, 10, 11, 7, 12, 0]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨28302505401589110,[2, 10, 11, 7, 12, 0]⟩,.terminal⟩,⟨⟨12642052364905950,[0, 9, 2, 10, 1, 3, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14213451374878412,[2, 5, 10, 11, 4, 0, 9]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨14298064212128527,[0, 8, 2, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t18063 : CornerProof.Search := .done
def c18067 : Cut := ⟨18067,[(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]⟩
def f18067 : AnnotatedLeaf := [⟨⟨6979530263855076,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3521101682537940,[2, 5, 1, 4, 12, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨23826905453461803,[0, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11368894825669424,[2, 5, 10, 3, 7, 12, 0, 9]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨26361161812403691,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t18067 : CornerProof.Search := .done
def c18083 : Cut := ⟨18083,[(62489100142917890,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-7265432098855454),(5099431487571146,5439393586742556),(-10225422953944712,-9687242798473938),(2549715743785573,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def f18083 : AnnotatedLeaf := [⟨⟨7682515072032252,[0, 9, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28204931824911876,[0, 9, 2, 10, 1, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3199764877151066,[0, 9, 8, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19454881983998246,[0, 9, 8, 5, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨13515500279834492,[0, 9, 8, 5, 10, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t18083 : CornerProof.Search := .done
def c18085 : Cut := ⟨18085,[(62489100142917890,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7265432098855454,-6996342021120067),(4759469388399736,5099431487571146),(-10225422953944712,-9687242798473938),(2549715743785573,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def f18085 : AnnotatedLeaf := [⟨⟨7682515072032252,[0, 9, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28204931824911876,[0, 9, 2, 10, 1, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3199764877151066,[0, 9, 8, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19454881983998246,[0, 9, 8, 5, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨13515500279834492,[0, 9, 8, 5, 10, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t18085 : CornerProof.Search := .done
def c18086 : Cut := ⟨18086,[(62489100142917890,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7265432098855454,-6996342021120067),(5099431487571146,5439393586742556),(-10225422953944712,-9687242798473938),(2549715743785573,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def f18086 : AnnotatedLeaf := [⟨⟨7425826682691545,[0, 9, 5, 10, 3, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6113697022534440,[0, 9, 5, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨23171069154042741,[0, 9, 8, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20437506606081121,[0, 9, 5, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14909494572578087,[0, 9, 2, 10, 1, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t18086 : CornerProof.Search := .done
def c18089 : Cut := ⟨18089,[(62489100142917890,63668139768255964),(88427971900355503,90196531338362613),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4759469388399736,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def f18089 : AnnotatedLeaf := [⟨⟨7682515072032252,[0, 9, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28204931824911876,[0, 9, 2, 10, 1, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3199764877151066,[0, 9, 8, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19454881983998246,[0, 9, 8, 5, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨13515500279834492,[0, 9, 8, 5, 10, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t18089 : CornerProof.Search := .done
def c18094 : Cut := ⟨18094,[(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-5439393586742557,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f18094 : AnnotatedLeaf := [⟨⟨10369040368160953,[4, 7, 12, 0, 2, 5, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨10488354917636022,[0, 9, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9655708593883088,[0, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24637690439932352,[4, 7, 12, 0, 2, 5, 10, 1, 6]⟩,(.rotate 8 .terminal)⟩,⟨⟨16906799718315518,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t18094 : CornerProof.Search := .done
def c18177 : Cut := ⟨18177,[(16506554754733027,18864634005409174),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
def f18177 : AnnotatedLeaf := [⟨⟨26489593304849222,[9, 8, 1, 4, 0]⟩,.terminal⟩,⟨⟨498903722688520,[9, 8, 1, 4, 7, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨3255053227904488,[9, 8, 3, 4, 0]⟩,.terminal⟩,⟨⟨22203591326457016,[9, 2, 1, 6, 7, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨19610452456028688,[9, 2, 1, 11, 4, 0]⟩,(.rotate 1 .terminal)⟩]
def t18177 : CornerProof.Search := .done
def c18182 : Cut := ⟨18182,[(56593902016227524,61310060517579817),(208247873825337209,208690013684838987),(3537118876014220,5305678314021330),(10878787173485113,13598483966856391),(-7603733495664270,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7050109956639286),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]⟩
def f18182 : AnnotatedLeaf := [⟨⟨3992634476238976,[0, 7, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1795974860697148,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10194667918312862,[0, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19846979006289374,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨36227337776389572,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t18182 : CornerProof.Search := .done
def c18187 : Cut := ⟨18187,[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-8019133275501938,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f18187 : AnnotatedLeaf := [⟨⟨3992634476238976,[0, 7, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1795974860697148,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10194667918312862,[0, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19846979006289374,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨36227337776389572,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t18187 : CornerProof.Search := .done
def c18194 : Cut := ⟨18194,[(58951981266903670,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-8610882487532389,-5381801554707744),(5439393586742556,6799241983428195),(-9149062643003164,-8879972565267777),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f18194 : AnnotatedLeaf := [⟨⟨89121696997237,[0, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨3599232218543790,[0, 9, 8, 10, 1, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨10120272909844,[0, 9, 7, 8, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19596777582004952,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨48762342267472110,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.rotate 6 .terminal)⟩]
def t18194 : CornerProof.Search := .done
def c18209 : Cut := ⟨18209,[(61310060517579817,66026219018932111),(208247873825337209,208690013684838987),(3537118876014220,5305678314021330),(10878787173485113,13598483966856391),(-7407693605324683,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6527436595405474),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]⟩
def f18209 : AnnotatedLeaf := [⟨⟨3992634476238976,[0, 7, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1795974860697148,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10194667918312862,[0, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19846979006289374,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨36227337776389572,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t18209 : CornerProof.Search := .done
def c18263 : Cut := ⟨18263,[(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-7534522176590841,-7265432098855454),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f18263 : AnnotatedLeaf := [⟨⟨13770000005583892,[0, 7, 2, 10, 3, 4, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17400122741861113,[2, 1, 3, 4, 12, 0, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21252227471647843,[0, 9, 2, 10, 1, 11, 4, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13192031375489662,[2, 10, 1, 3, 6, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6443212443345424,[0, 2, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t18263 : CornerProof.Search := .done
def c18274 : Cut := ⟨18274,[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]⟩
def f18274 : AnnotatedLeaf := [⟨⟨7457272552129375,[2, 1, 5, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨7328197513182417,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5012828775951916,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17182437902976352,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35076857293687874,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t18274 : CornerProof.Search := .done
def cuts : List Cut := [c17972,c18018,c18060,c18062,c18063,c18067,c18083,c18085,c18086,c18089,c18094,c18177,c18182,c18187,c18194,c18209,c18263,c18274]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17972,t17972,c17972.box),(f18018,t18018,c18018.box),(f18060,t18060,c18060.box),(f18062,t18062,c18062.box),(f18063,t18063,c18063.box),(f18067,t18067,c18067.box),(f18083,t18083,c18083.box),(f18085,t18085,c18085.box),(f18086,t18086,c18086.box),(f18089,t18089,c18089.box),(f18094,t18094,c18094.box),(f18177,t18177,c18177.box),(f18182,t18182,c18182.box),(f18187,t18187,c18187.box),(f18194,t18194,c18194.box),(f18209,t18209,c18209.box),(f18263,t18263,c18263.box),(f18274,t18274,c18274.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17972 : FifthStrict.CornerKernel.rawCheck f17972 t17972 c17972.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17972 : StrictCut c17972 := physical c17972 f17972 t17972 check17972
theorem check18018 : FifthStrict.CornerKernel.rawCheck f18018 t18018 c18018.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18018 : StrictCut c18018 := physical c18018 f18018 t18018 check18018
theorem check18060 : FifthStrict.CornerKernel.rawCheck f18060 t18060 c18060.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18060 : StrictCut c18060 := physical c18060 f18060 t18060 check18060
theorem check18062 : FifthStrict.CornerKernel.rawCheck f18062 t18062 c18062.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18062 : StrictCut c18062 := physical c18062 f18062 t18062 check18062
theorem check18063 : FifthStrict.CornerKernel.rawCheck f18063 t18063 c18063.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18063 : StrictCut c18063 := physical c18063 f18063 t18063 check18063
theorem check18067 : FifthStrict.CornerKernel.rawCheck f18067 t18067 c18067.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18067 : StrictCut c18067 := physical c18067 f18067 t18067 check18067
theorem check18083 : FifthStrict.CornerKernel.rawCheck f18083 t18083 c18083.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18083 : StrictCut c18083 := physical c18083 f18083 t18083 check18083
theorem check18085 : FifthStrict.CornerKernel.rawCheck f18085 t18085 c18085.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18085 : StrictCut c18085 := physical c18085 f18085 t18085 check18085
theorem check18086 : FifthStrict.CornerKernel.rawCheck f18086 t18086 c18086.box = true := check_of_batch batchCheckOK 8 rfl
theorem area18086 : StrictCut c18086 := physical c18086 f18086 t18086 check18086
theorem check18089 : FifthStrict.CornerKernel.rawCheck f18089 t18089 c18089.box = true := check_of_batch batchCheckOK 9 rfl
theorem area18089 : StrictCut c18089 := physical c18089 f18089 t18089 check18089
theorem check18094 : FifthStrict.CornerKernel.rawCheck f18094 t18094 c18094.box = true := check_of_batch batchCheckOK 10 rfl
theorem area18094 : StrictCut c18094 := physical c18094 f18094 t18094 check18094
theorem check18177 : FifthStrict.CornerKernel.rawCheck f18177 t18177 c18177.box = true := check_of_batch batchCheckOK 11 rfl
theorem area18177 : StrictCut c18177 := physical c18177 f18177 t18177 check18177
theorem check18182 : FifthStrict.CornerKernel.rawCheck f18182 t18182 c18182.box = true := check_of_batch batchCheckOK 12 rfl
theorem area18182 : StrictCut c18182 := physical c18182 f18182 t18182 check18182
theorem check18187 : FifthStrict.CornerKernel.rawCheck f18187 t18187 c18187.box = true := check_of_batch batchCheckOK 13 rfl
theorem area18187 : StrictCut c18187 := physical c18187 f18187 t18187 check18187
theorem check18194 : FifthStrict.CornerKernel.rawCheck f18194 t18194 c18194.box = true := check_of_batch batchCheckOK 14 rfl
theorem area18194 : StrictCut c18194 := physical c18194 f18194 t18194 check18194
theorem check18209 : FifthStrict.CornerKernel.rawCheck f18209 t18209 c18209.box = true := check_of_batch batchCheckOK 15 rfl
theorem area18209 : StrictCut c18209 := physical c18209 f18209 t18209 check18209
theorem check18263 : FifthStrict.CornerKernel.rawCheck f18263 t18263 c18263.box = true := check_of_batch batchCheckOK 16 rfl
theorem area18263 : StrictCut c18263 := physical c18263 f18263 t18263 check18263
theorem check18274 : FifthStrict.CornerKernel.rawCheck f18274 t18274 c18274.box = true := check_of_batch batchCheckOK 17 rfl
theorem area18274 : StrictCut c18274 := physical c18274 f18274 t18274 check18274
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17972
  · exact area18018
  · exact area18060
  · exact area18062
  · exact area18063
  · exact area18067
  · exact area18083
  · exact area18085
  · exact area18086
  · exact area18089
  · exact area18094
  · exact area18177
  · exact area18182
  · exact area18187
  · exact area18194
  · exact area18209
  · exact area18263
  · exact area18274
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0646
