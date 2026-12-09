import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0697
def c32304 : Cut := ⟨32304,[(0,589519812669036),(121809531292739705,122030601222490594),(7074237752028440,7958517471031995),(-15298294462713442,-14958332363542032),(10225422953944710,10763603109415485),(-12578597669342164,-12238635570170754),(11301783264886259,11839963420357033),(-5099431487571148,-4759469388399738),(3229080932824645,3767261088295419)]⟩
def f32304 : AnnotatedLeaf := [⟨⟨952579631788007,[4, 7, 12, 9, 2, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨21469032393781894,[9, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨5512042773627535,[4, 7, 12, 9, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨16375055819201806,[4, 7, 0, 2, 8, 5, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨27748883419528691,[4, 7, 12, 9, 8, 5, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩]
def t32304 : CornerProof.Search := .done
def c32335 : Cut := ⟨32335,[(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f32335 : AnnotatedLeaf := [⟨⟨952579631788007,[4, 7, 12, 9, 2, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21469032393781894,[9, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5512042773627535,[4, 7, 12, 9, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16375055819201806,[4, 7, 0, 2, 8, 5, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨27748883419528691,[4, 7, 12, 9, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t32335 : CornerProof.Search := .done
def c32343 : Cut := ⟨32343,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f32343 : AnnotatedLeaf := [⟨⟨11990562002447014,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨18327965579004495,[4, 7, 0, 2, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨26288818824524598,[4, 7, 12, 0, 2, 8, 5, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6355283731787150,[9, 10, 1, 6, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨9094963900164677,[9, 8, 10, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def t32343 : CornerProof.Search := .done
def c32506 : Cut := ⟨32506,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f32506 : AnnotatedLeaf := [⟨⟨14313435898392040,[0, 9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9794088223440395,[0, 9, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5543234854305126,[0, 9, 8, 3, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨1131425068112095,[0, 9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨41275409993678277,[0, 9, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t32506 : CornerProof.Search := .done
def c32519 : Cut := ⟨32519,[(7074237752028440,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]⟩
def f32519 : AnnotatedLeaf := [⟨⟨14089786117777069,[8, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15827636222850706,[0, 8, 3, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨11007281572210239,[0, 2, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17629879371857240,[0, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13503010753232680,[0, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t32519 : CornerProof.Search := .done
def c32523 : Cut := ⟨32523,[(8253277377366513,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(3767261088295419,4305441243766194),(-1019886297514230,-679924198342820),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]⟩
def f32523 : AnnotatedLeaf := [⟨⟨14089786117777069,[8, 10, 1, 11, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨15827636222850706,[0, 8, 3, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨11007281572210239,[0, 2, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17629879371857240,[0, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13503010753232680,[0, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t32523 : CornerProof.Search := .done
def c32529 : Cut := ⟨32529,[(9432317002704587,14148475504056880),(132641957850533254,134410517288540364),(7074237752028440,10611356628042660),(5439393586742556,5779355685913965),(4305441243766194,5381801554707742),(-339962099171410,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
def f32529 : AnnotatedLeaf := [⟨⟨5277988106919705,[0, 9, 8, 2, 3, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20830048275938077,[0, 9, 8, 2, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4446348283640293,[0, 8, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5720091998762265,[0, 9, 8, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35783117372667593,[0, 9, 8, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def t32529 : CornerProof.Search := .done
def c32535 : Cut := ⟨32535,[(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(0,14148475504056880),(5439393586742556,6799241983428195),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
def f32535 : AnnotatedLeaf := [⟨⟨5277988106919705,[0, 9, 8, 2, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨20830048275938077,[0, 9, 8, 2, 3, 1, 11, 4, 7]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4446348283640293,[0, 8, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5720091998762265,[0, 9, 8, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨35783117372667593,[0, 9, 8, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩]
def t32535 : CornerProof.Search := .done
def c32537 : Cut := ⟨32537,[(14148475504056880,15327515129394953),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291),(-1359848396685640,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
def f32537 : AnnotatedLeaf := [⟨⟨5277988106919705,[0, 9, 8, 2, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨20830048275938077,[0, 9, 8, 2, 3, 1, 11, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4446348283640293,[0, 8, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5720091998762265,[0, 9, 8, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨35783117372667593,[0, 9, 8, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t32537 : CornerProof.Search := .done
def c32541 : Cut := ⟨32541,[(14148475504056880,16506554754733027),(130873398412526144,134410517288540364),(3537118876014220,10611356628042660),(2719696793371278,5439393586742556),(2152720621883097,3229080932824645),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]⟩
def f32541 : AnnotatedLeaf := [⟨⟨27233115121358751,[0, 9, 8, 2, 5, 3, 1, 11, 4]⟩,(.cut 4 8 true (.side 3 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18303708020162007,[0, 9, 8, 2, 10, 1, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14366124324781543,[0, 2, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨10995883357870131,[0, 9, 2, 3, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1158763213755501,[0, 9, 8, 2, 3, 1, 4, 7]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩]
def t32541 : CornerProof.Search := .done
def c32544 : Cut := ⟨32544,[(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]⟩
def f32544 : AnnotatedLeaf := [⟨⟨5277988106919705,[0, 9, 8, 2, 3, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20830048275938077,[0, 9, 8, 2, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4446348283640293,[0, 8, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5720091998762265,[0, 9, 8, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35783117372667593,[0, 9, 8, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def t32544 : CornerProof.Search := .done
def c32545 : Cut := ⟨32545,[(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,14148475504056880),(5439393586742556,6799241983428195),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
def f32545 : AnnotatedLeaf := [⟨⟨5277988106919705,[0, 9, 8, 2, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨20830048275938077,[0, 9, 8, 2, 3, 1, 11, 4, 7]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4446348283640293,[0, 8, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5720091998762265,[0, 9, 8, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨35783117372667593,[0, 9, 8, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t32545 : CornerProof.Search := .done
def c32557 : Cut := ⟨32557,[(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,10763603109415485),(-1359848396685640,0),(2152720621883097,3229080932824645)]⟩
def f32557 : AnnotatedLeaf := [⟨⟨18376934748663201,[0, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨26668623351597809,[0, 8, 5, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 8 true) (.cut 1 6 true (.side 5 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨4775852024677831,[0, 9, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1384479735969233,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩,⟨⟨20851704177019860,[0, 9, 2, 5, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t32557 : CornerProof.Search := .done
def c32607 : Cut := ⟨32607,[(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f32607 : AnnotatedLeaf := [⟨⟨22060222344764794,[0, 9, 2, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3976861853568112,[0, 9, 8, 10, 1, 6, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3627833603371867,[0, 9, 2, 1, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18526992507992372,[0, 9, 8, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23865683728230788,[0, 9, 2, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t32607 : CornerProof.Search := .done
def c32613 : Cut := ⟨32613,[(58362461454234633,58951981266903670),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5381801554707744,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]⟩
def f32613 : AnnotatedLeaf := [⟨⟨11265741414177033,[0, 2, 8, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨22820674524578646,[0, 9, 2, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13556130949482963,[0, 9, 2, 8, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15559387546081513,[0, 7, 2, 8, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8855659603607778,[0, 9, 2, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t32613 : CornerProof.Search := .done
def c32632 : Cut := ⟨32632,[(63668139768255964,66026219018932111),(211342852841849652,212227132560853208),(7958517471031995,8842797190035550),(17678029156913308,19037877553598947),(-5919981710178518,-5381801554707744),(9518938776799473,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-1076360310941549,-538180155470775)]⟩
def f32632 : AnnotatedLeaf := [⟨⟨6517217963879767,[0, 9, 7, 8, 1, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨19992339329743226,[0, 2, 10, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10161642615733920,[0, 9, 8, 1, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17161476043457905,[0, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18224918085113116,[0, 9, 7, 8, 1, 3, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t32632 : CornerProof.Search := .done
def c32709 : Cut := ⟨32709,[(60720540704910780,61310060517579817),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f32709 : AnnotatedLeaf := [⟨⟨19750635441447259,[0, 7, 2, 8, 10, 11, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨5100926452366526,[0, 9, 2, 8, 10, 1, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨9269977294141461,[0, 7, 2, 8, 3, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26752674689237894,[0, 9, 2, 8, 3, 6, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11183380160734795,[0, 2, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t32709 : CornerProof.Search := .done
def c32745 : Cut := ⟨32745,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-8839014578456656,-8159090380113836),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-3229080932824647,-2152720621883098),(-4079545190056918,-3399620991714099),(-538180155470775,0)]⟩
def f32745 : AnnotatedLeaf := [⟨⟨8156476995293267,[4, 12, 0, 9, 2, 7, 1, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨26617710770299935,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13670817541479484,[4, 12, 0, 9, 6, 2, 1, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16737802466557614,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6874786264297633,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t32745 : CornerProof.Search := .done
def cuts : List Cut := [c32304,c32335,c32343,c32506,c32519,c32523,c32529,c32535,c32537,c32541,c32544,c32545,c32557,c32607,c32613,c32632,c32709,c32745]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32304,t32304,c32304.box),(f32335,t32335,c32335.box),(f32343,t32343,c32343.box),(f32506,t32506,c32506.box),(f32519,t32519,c32519.box),(f32523,t32523,c32523.box),(f32529,t32529,c32529.box),(f32535,t32535,c32535.box),(f32537,t32537,c32537.box),(f32541,t32541,c32541.box),(f32544,t32544,c32544.box),(f32545,t32545,c32545.box),(f32557,t32557,c32557.box),(f32607,t32607,c32607.box),(f32613,t32613,c32613.box),(f32632,t32632,c32632.box),(f32709,t32709,c32709.box),(f32745,t32745,c32745.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32304 : FifthStrict.CornerKernel.rawCheck f32304 t32304 c32304.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32304 : StrictCut c32304 := physical c32304 f32304 t32304 check32304
theorem check32335 : FifthStrict.CornerKernel.rawCheck f32335 t32335 c32335.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32335 : StrictCut c32335 := physical c32335 f32335 t32335 check32335
theorem check32343 : FifthStrict.CornerKernel.rawCheck f32343 t32343 c32343.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32343 : StrictCut c32343 := physical c32343 f32343 t32343 check32343
theorem check32506 : FifthStrict.CornerKernel.rawCheck f32506 t32506 c32506.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32506 : StrictCut c32506 := physical c32506 f32506 t32506 check32506
theorem check32519 : FifthStrict.CornerKernel.rawCheck f32519 t32519 c32519.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32519 : StrictCut c32519 := physical c32519 f32519 t32519 check32519
theorem check32523 : FifthStrict.CornerKernel.rawCheck f32523 t32523 c32523.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32523 : StrictCut c32523 := physical c32523 f32523 t32523 check32523
theorem check32529 : FifthStrict.CornerKernel.rawCheck f32529 t32529 c32529.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32529 : StrictCut c32529 := physical c32529 f32529 t32529 check32529
theorem check32535 : FifthStrict.CornerKernel.rawCheck f32535 t32535 c32535.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32535 : StrictCut c32535 := physical c32535 f32535 t32535 check32535
theorem check32537 : FifthStrict.CornerKernel.rawCheck f32537 t32537 c32537.box = true := check_of_batch batchCheckOK 8 rfl
theorem area32537 : StrictCut c32537 := physical c32537 f32537 t32537 check32537
theorem check32541 : FifthStrict.CornerKernel.rawCheck f32541 t32541 c32541.box = true := check_of_batch batchCheckOK 9 rfl
theorem area32541 : StrictCut c32541 := physical c32541 f32541 t32541 check32541
theorem check32544 : FifthStrict.CornerKernel.rawCheck f32544 t32544 c32544.box = true := check_of_batch batchCheckOK 10 rfl
theorem area32544 : StrictCut c32544 := physical c32544 f32544 t32544 check32544
theorem check32545 : FifthStrict.CornerKernel.rawCheck f32545 t32545 c32545.box = true := check_of_batch batchCheckOK 11 rfl
theorem area32545 : StrictCut c32545 := physical c32545 f32545 t32545 check32545
theorem check32557 : FifthStrict.CornerKernel.rawCheck f32557 t32557 c32557.box = true := check_of_batch batchCheckOK 12 rfl
theorem area32557 : StrictCut c32557 := physical c32557 f32557 t32557 check32557
theorem check32607 : FifthStrict.CornerKernel.rawCheck f32607 t32607 c32607.box = true := check_of_batch batchCheckOK 13 rfl
theorem area32607 : StrictCut c32607 := physical c32607 f32607 t32607 check32607
theorem check32613 : FifthStrict.CornerKernel.rawCheck f32613 t32613 c32613.box = true := check_of_batch batchCheckOK 14 rfl
theorem area32613 : StrictCut c32613 := physical c32613 f32613 t32613 check32613
theorem check32632 : FifthStrict.CornerKernel.rawCheck f32632 t32632 c32632.box = true := check_of_batch batchCheckOK 15 rfl
theorem area32632 : StrictCut c32632 := physical c32632 f32632 t32632 check32632
theorem check32709 : FifthStrict.CornerKernel.rawCheck f32709 t32709 c32709.box = true := check_of_batch batchCheckOK 16 rfl
theorem area32709 : StrictCut c32709 := physical c32709 f32709 t32709 check32709
theorem check32745 : FifthStrict.CornerKernel.rawCheck f32745 t32745 c32745.box = true := check_of_batch batchCheckOK 17 rfl
theorem area32745 : StrictCut c32745 := physical c32745 f32745 t32745 check32745
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32304
  · exact area32335
  · exact area32343
  · exact area32506
  · exact area32519
  · exact area32523
  · exact area32529
  · exact area32535
  · exact area32537
  · exact area32541
  · exact area32544
  · exact area32545
  · exact area32557
  · exact area32607
  · exact area32613
  · exact area32632
  · exact area32709
  · exact area32745
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0697
