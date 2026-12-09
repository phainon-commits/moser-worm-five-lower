import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0510
def c20202 : Cut := ⟨20202,[(0,9432317002704587),(134410517288540364,137947636164554584),(0,14148475504056880),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f20202 : AnnotatedLeaf := [⟨⟨4208411441996075,[4, 0, 8, 5, 1]⟩,.terminal⟩,⟨⟨2974471621244714,[4, 0, 8, 1, 6]⟩,.terminal⟩,⟨⟨26823033119903488,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨38051677854783657,[8, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩]
def t20202 : CornerProof.Search := .done
def c20204 : Cut := ⟨20204,[(2358079250676146,3537118876014219),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-4079545190056918,-3399620991714099),(8610882487532388,9687242798473936),(0,679924198342819),(9687242798473936,11839963420357033),(-4079545190056918,0),(114013128166511,4305441243766194)]⟩
def f20204 : AnnotatedLeaf := [⟨⟨19667404164615477,[0, 9, 2, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18681496815706924,[0, 9, 2, 8, 5, 10, 1, 6, 4, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16268525639734825,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨17440167417870708,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t20204 : CornerProof.Search := .done
def c20207 : Cut := ⟨20207,[(2358079250676146,3537118876014219),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-3399620991714099,-2719696793371279),(8610882487532388,10763603109415485),(0,679924198342819),(8610882487532388,12916323731298582),(-2719696793371279,0),(1688556585856201,4305441243766194)]⟩
def f20207 : AnnotatedLeaf := [⟨⟨19667404164615477,[0, 9, 2, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18681496815706924,[0, 9, 2, 8, 5, 10, 1, 6, 4, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16268525639734825,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨17440167417870708,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t20207 : CornerProof.Search := .done
def c20208 : Cut := ⟨20208,[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f20208 : AnnotatedLeaf := [⟨⟨21233835037747811,[4, 12, 0, 2, 10, 1, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨19149879698431049,[0, 2, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨29141436055988369,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨2532443245760706,[0, 8, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t20208 : CornerProof.Search := .done
def c20211 : Cut := ⟨20211,[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]⟩
def f20211 : AnnotatedLeaf := [⟨⟨14144023292348665,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨2393511376596780,[0, 9, 2, 5, 10, 1, 6, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨43853207112542174,[0, 9, 8, 5, 10, 1, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨11666852256440315,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t20211 : CornerProof.Search := .done
def c20217 : Cut := ⟨20217,[(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f20217 : AnnotatedLeaf := [⟨⟨17887497160045848,[9, 2, 3, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨8295718784169150,[9, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨13982119173975072,[9, 8, 3, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨31892258919737864,[9, 8, 5, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def t20217 : CornerProof.Search := .done
def c20218 : Cut := ⟨20218,[(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]⟩
def f20218 : AnnotatedLeaf := [⟨⟨24312928833471379,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨3286827243455121,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2901107121524827,[0, 9, 8, 10, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨41556730839476607,[4, 7, 0, 9, 8, 5, 1, 6]⟩,(.rotate 7 .terminal)⟩]
def t20218 : CornerProof.Search := .done
def c20227 : Cut := ⟨20227,[(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]⟩
def f20227 : AnnotatedLeaf := [⟨⟨6025763267032511,[0, 9, 2, 5, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨626626456639094,[0, 9, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨35503260449231058,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨29901943865025271,[0, 9, 8, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t20227 : CornerProof.Search := .done
def c20228 : Cut := ⟨20228,[(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f20228 : AnnotatedLeaf := [⟨⟨6025763267032511,[0, 9, 2, 5, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨626626456639094,[0, 9, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨35503260449231058,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨29901943865025271,[0, 9, 8, 5, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t20228 : CornerProof.Search := .done
def c20230 : Cut := ⟨20230,[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f20230 : AnnotatedLeaf := [⟨⟨19153943583465656,[0, 8, 2, 3, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨2343972859215642,[0, 8, 5, 1, 4, 7]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨13273632106701121,[0, 8, 1, 4, 7]⟩,.terminal⟩,⟨⟨37286045488545514,[0, 8, 2, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t20230 : CornerProof.Search := .done
def c20234 : Cut := ⟨20234,[(9432317002704587,14148475504056880),(141484755040568805,143253314478575915),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,6996342021120065),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f20234 : AnnotatedLeaf := [⟨⟨2968226104307297,[0, 8, 3, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨2755600861450563,[0, 8, 10, 1, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9908795770755358,[0, 8, 2, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨56424971301414716,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t20234 : CornerProof.Search := .done
def c20243 : Cut := ⟨20243,[(16506554754733027,18864634005409174),(141484755040568805,162707468296654125),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]⟩
def f20243 : AnnotatedLeaf := [⟨⟨6987690065803931,[0, 9, 2, 1, 6, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2039899686609943,[0, 9, 2, 1, 11, 6, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9027589752413874,[0, 9, 8, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨54002414533100186,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t20243 : CornerProof.Search := .done
def c20244 : Cut := ⟨20244,[(56593902016227524,58951981266903670),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-7534522176590841,-6458161865649292),(0,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f20244 : AnnotatedLeaf := [⟨⟨9500252467754132,[0, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26769578391975971,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18866948851223502,[0, 9, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨16920814326974329,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t20244 : CornerProof.Search := .done
def c20245 : Cut := ⟨20245,[(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]⟩
def f20245 : AnnotatedLeaf := [⟨⟨22666496300143286,[0, 7, 8, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 2 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨22005560700966943,[0, 2, 10, 1, 6]⟩,.terminal⟩,⟨⟨12646428193777039,[0, 2, 10, 1, 11, 3, 6, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14739108843040666,[0, 2, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩]
def t20245 : CornerProof.Search := .done
def c20246 : Cut := ⟨20246,[(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(10878787173485113,13598483966856391),(-5403794973560000,-4305441243766195),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]⟩
def f20246 : AnnotatedLeaf := [⟨⟨22666496300143286,[0, 7, 8, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 2 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨22005560700966943,[0, 2, 10, 1, 6]⟩,.terminal⟩,⟨⟨12646428193777039,[0, 2, 10, 1, 11, 3, 6, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14739108843040666,[0, 2, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩]
def t20246 : CornerProof.Search := .done
def c20249 : Cut := ⟨20249,[(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-5632750052280171,-4305441243766195),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]⟩
def f20249 : AnnotatedLeaf := [⟨⟨23177038621305625,[0, 7, 2, 10, 3, 4, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13041799781524647,[0, 9, 2, 10, 1, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨15620448085964730,[0, 2, 10, 1, 11, 4, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20218307549132932,[0, 9, 8, 10, 1, 11, 4, 6, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t20249 : CornerProof.Search := .done
def c20263 : Cut := ⟨20263,[(61310060517579817,62489100142917890),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f20263 : AnnotatedLeaf := [⟨⟨15594796735408732,[0, 9, 7, 2, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24100855527684672,[0, 9, 7, 2, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9921115015353662,[0, 9, 8, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22440826759480868,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t20263 : CornerProof.Search := .done
def c20280 : Cut := ⟨20280,[(63668139768255964,66026219018932111),(211342852841849652,212227132560853208),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-6996342021120067,-5381801554707744),(8159090380113834,9518938776799473),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]⟩
def f20280 : AnnotatedLeaf := [⟨⟨4365225339869235,[0, 9, 2, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨9624949296658524,[0, 9, 7, 8, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨33103003112738041,[0, 9, 7, 8, 10, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24964416288662134,[0, 9, 2, 10, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t20280 : CornerProof.Search := .done
def cuts : List Cut := [c20202,c20204,c20207,c20208,c20211,c20217,c20218,c20227,c20228,c20230,c20234,c20243,c20244,c20245,c20246,c20249,c20263,c20280]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20202,t20202,c20202.box),(f20204,t20204,c20204.box),(f20207,t20207,c20207.box),(f20208,t20208,c20208.box),(f20211,t20211,c20211.box),(f20217,t20217,c20217.box),(f20218,t20218,c20218.box),(f20227,t20227,c20227.box),(f20228,t20228,c20228.box),(f20230,t20230,c20230.box),(f20234,t20234,c20234.box),(f20243,t20243,c20243.box),(f20244,t20244,c20244.box),(f20245,t20245,c20245.box),(f20246,t20246,c20246.box),(f20249,t20249,c20249.box),(f20263,t20263,c20263.box),(f20280,t20280,c20280.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20202 : FifthStrict.CornerKernel.rawCheck f20202 t20202 c20202.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20202 : StrictCut c20202 := physical c20202 f20202 t20202 check20202
theorem check20204 : FifthStrict.CornerKernel.rawCheck f20204 t20204 c20204.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20204 : StrictCut c20204 := physical c20204 f20204 t20204 check20204
theorem check20207 : FifthStrict.CornerKernel.rawCheck f20207 t20207 c20207.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20207 : StrictCut c20207 := physical c20207 f20207 t20207 check20207
theorem check20208 : FifthStrict.CornerKernel.rawCheck f20208 t20208 c20208.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20208 : StrictCut c20208 := physical c20208 f20208 t20208 check20208
theorem check20211 : FifthStrict.CornerKernel.rawCheck f20211 t20211 c20211.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20211 : StrictCut c20211 := physical c20211 f20211 t20211 check20211
theorem check20217 : FifthStrict.CornerKernel.rawCheck f20217 t20217 c20217.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20217 : StrictCut c20217 := physical c20217 f20217 t20217 check20217
theorem check20218 : FifthStrict.CornerKernel.rawCheck f20218 t20218 c20218.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20218 : StrictCut c20218 := physical c20218 f20218 t20218 check20218
theorem check20227 : FifthStrict.CornerKernel.rawCheck f20227 t20227 c20227.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20227 : StrictCut c20227 := physical c20227 f20227 t20227 check20227
theorem check20228 : FifthStrict.CornerKernel.rawCheck f20228 t20228 c20228.box = true := check_of_batch batchCheckOK 8 rfl
theorem area20228 : StrictCut c20228 := physical c20228 f20228 t20228 check20228
theorem check20230 : FifthStrict.CornerKernel.rawCheck f20230 t20230 c20230.box = true := check_of_batch batchCheckOK 9 rfl
theorem area20230 : StrictCut c20230 := physical c20230 f20230 t20230 check20230
theorem check20234 : FifthStrict.CornerKernel.rawCheck f20234 t20234 c20234.box = true := check_of_batch batchCheckOK 10 rfl
theorem area20234 : StrictCut c20234 := physical c20234 f20234 t20234 check20234
theorem check20243 : FifthStrict.CornerKernel.rawCheck f20243 t20243 c20243.box = true := check_of_batch batchCheckOK 11 rfl
theorem area20243 : StrictCut c20243 := physical c20243 f20243 t20243 check20243
theorem check20244 : FifthStrict.CornerKernel.rawCheck f20244 t20244 c20244.box = true := check_of_batch batchCheckOK 12 rfl
theorem area20244 : StrictCut c20244 := physical c20244 f20244 t20244 check20244
theorem check20245 : FifthStrict.CornerKernel.rawCheck f20245 t20245 c20245.box = true := check_of_batch batchCheckOK 13 rfl
theorem area20245 : StrictCut c20245 := physical c20245 f20245 t20245 check20245
theorem check20246 : FifthStrict.CornerKernel.rawCheck f20246 t20246 c20246.box = true := check_of_batch batchCheckOK 14 rfl
theorem area20246 : StrictCut c20246 := physical c20246 f20246 t20246 check20246
theorem check20249 : FifthStrict.CornerKernel.rawCheck f20249 t20249 c20249.box = true := check_of_batch batchCheckOK 15 rfl
theorem area20249 : StrictCut c20249 := physical c20249 f20249 t20249 check20249
theorem check20263 : FifthStrict.CornerKernel.rawCheck f20263 t20263 c20263.box = true := check_of_batch batchCheckOK 16 rfl
theorem area20263 : StrictCut c20263 := physical c20263 f20263 t20263 check20263
theorem check20280 : FifthStrict.CornerKernel.rawCheck f20280 t20280 c20280.box = true := check_of_batch batchCheckOK 17 rfl
theorem area20280 : StrictCut c20280 := physical c20280 f20280 t20280 check20280
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20202
  · exact area20204
  · exact area20207
  · exact area20208
  · exact area20211
  · exact area20217
  · exact area20218
  · exact area20227
  · exact area20228
  · exact area20230
  · exact area20234
  · exact area20243
  · exact area20244
  · exact area20245
  · exact area20246
  · exact area20249
  · exact area20263
  · exact area20280
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0510
