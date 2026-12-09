import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0496
def c18104 : Cut := ⟨18104,[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(7534522176590839,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f18104 : AnnotatedLeaf := [⟨⟨22602351976422658,[7, 9, 8, 5, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨30671494222924092,[7, 12, 0, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6386775697885833,[7, 12, 0, 2, 3, 1, 11, 6, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨12396972140695352,[9, 2, 3, 10, 1, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩]
def t18104 : CornerProof.Search := .done
def c18105 : Cut := ⟨18105,[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f18105 : AnnotatedLeaf := [⟨⟨17860379869796743,[4, 7, 12, 0, 2, 3, 1, 11, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨1957285799160646,[4, 7, 12, 0, 2, 3, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨26220303987866320,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨26019624381104225,[0, 9, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t18105 : CornerProof.Search := .done
def c18111 : Cut := ⟨18111,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(7534522176590839,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f18111 : AnnotatedLeaf := [⟨⟨22602351976422658,[7, 9, 8, 5, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨30671494222924092,[7, 12, 0, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6386775697885833,[7, 12, 0, 2, 3, 1, 11, 6, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨12396972140695352,[9, 2, 3, 10, 1, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩]
def t18111 : CornerProof.Search := .done
def c18113 : Cut := ⟨18113,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f18113 : AnnotatedLeaf := [⟨⟨2318954176679271,[4, 7, 12, 9, 2, 10, 1, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨15679176538315116,[4, 7, 0, 9, 2, 3, 10, 1, 6]⟩,(.rotate 8 .terminal)⟩,⟨⟨43970876370972575,[4, 7, 0, 9, 8, 5, 1, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨10088586951960972,[0, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t18113 : CornerProof.Search := .done
def c18116 : Cut := ⟨18116,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f18116 : AnnotatedLeaf := [⟨⟨20113785827139310,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨20006783038288564,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 2 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨5862683018746348,[0, 9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨26074342153753712,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t18116 : CornerProof.Search := .done
def c18123 : Cut := ⟨18123,[(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f18123 : AnnotatedLeaf := [⟨⟨20113785827139310,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨20006783038288564,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨5862683018746348,[0, 9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨26074342153753712,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t18123 : CornerProof.Search := .done
def c18143 : Cut := ⟨18143,[(0,4716158501352293),(123799160660497704,124241300519999481),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(10225422953944710,10494513031680097),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f18143 : AnnotatedLeaf := [⟨⟨5519591100352976,[4, 7, 0, 8, 1, 11, 6]⟩,(.rotate 2 .terminal)⟩,⟨⟨517034566787002,[4, 7, 12, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8457181270006066,[4, 7, 12, 0, 8, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨57563787100781891,[4, 7, 12, 0, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t18143 : CornerProof.Search := .done
def c18145 : Cut := ⟨18145,[(0,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]⟩
def f18145 : AnnotatedLeaf := [⟨⟨5519591100352976,[4, 7, 0, 8, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨517034566787002,[4, 7, 12, 2, 1, 11, 6]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨8457181270006066,[4, 7, 12, 0, 8, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨57563787100781891,[4, 7, 12, 0, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t18145 : CornerProof.Search := .done
def c18146 : Cut := ⟨18146,[(0,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(6458161865649291,8204652036536047)]⟩
def f18146 : AnnotatedLeaf := [⟨⟨5519591100352976,[4, 7, 0, 8, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨517034566787002,[4, 7, 12, 2, 1, 11, 6]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨8457181270006066,[4, 7, 12, 0, 8, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨57563787100781891,[4, 7, 12, 0, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t18146 : CornerProof.Search := .done
def c18147 : Cut := ⟨18147,[(0,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]⟩
def f18147 : AnnotatedLeaf := [⟨⟨22050563694862579,[4, 7, 0, 8, 1, 11]⟩,.terminal⟩,⟨⟨20039185917182322,[4, 7, 0, 8, 10, 1, 11]⟩,.terminal⟩,⟨⟨29928375599324699,[4, 7, 2, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨39468826558334,[4, 7, 2, 8, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩]
def t18147 : CornerProof.Search := .done
def c18148 : Cut := ⟨18148,[(0,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f18148 : AnnotatedLeaf := [⟨⟨5519591100352976,[4, 7, 0, 8, 1, 11, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨517034566787002,[4, 7, 12, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8457181270006066,[4, 7, 12, 0, 8, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨57563787100781891,[4, 7, 12, 0, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t18148 : CornerProof.Search := .done
def c18150 : Cut := ⟨18150,[(0,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f18150 : AnnotatedLeaf := [⟨⟨7877767805214569,[4, 7, 0, 8, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨539796767593015,[4, 7, 12, 2, 1, 11, 6]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨20073783218038129,[4, 7, 12, 9, 8, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨43566246247082222,[9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t18150 : CornerProof.Search := .done
def c18151 : Cut := ⟨18151,[(0,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f18151 : AnnotatedLeaf := [⟨⟨22050563694862579,[4, 7, 0, 8, 1, 11]⟩,.terminal⟩,⟨⟨20039185917182322,[4, 7, 0, 8, 10, 1, 11]⟩,.terminal⟩,⟨⟨29928375599324699,[4, 7, 2, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨39468826558334,[4, 7, 2, 8, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩]
def t18151 : CornerProof.Search := .done
def c18152 : Cut := ⟨18152,[(0,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f18152 : AnnotatedLeaf := [⟨⟨7877767805214569,[4, 7, 0, 8, 1, 11, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨539796767593015,[4, 7, 12, 2, 1, 11, 6]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨20073783218038129,[4, 7, 12, 9, 8, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨43566246247082222,[9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t18152 : CornerProof.Search := .done
def c18155 : Cut := ⟨18155,[(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-13598483966856393,-12238635570170754),(7534522176590839,8610882487532388),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]⟩
def f18155 : AnnotatedLeaf := [⟨⟨22602351976422658,[7, 9, 8, 5, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨30671494222924092,[7, 12, 0, 2, 10, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨6386775697885833,[7, 12, 0, 2, 3, 1, 11, 6, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨12396972140695352,[9, 2, 3, 10, 1, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩]
def t18155 : CornerProof.Search := .done
def c18181 : Cut := ⟨18181,[(56593902016227524,58951981266903670),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,3399620991714097),(-7534522176590841,-6458161865649292),(1019886297514229,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f18181 : AnnotatedLeaf := [⟨⟨14894014151420543,[0, 2, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22731057238270290,[0, 9, 7, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15594160827141347,[2, 10, 1, 3, 6, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18838361821095753,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t18181 : CornerProof.Search := .done
def c18190 : Cut := ⟨18190,[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f18190 : AnnotatedLeaf := [⟨⟨41602632277955570,[0, 7, 2, 10, 3, 4, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1919095130205356,[0, 7, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11457032143874509,[0, 7, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17078834485892498,[0, 9, 2, 10, 1, 4, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t18190 : CornerProof.Search := .done
def c18193 : Cut := ⟨18193,[(58951981266903670,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4574531321501583),(0,2719696793371278),(-7534522176590841,-5381801554707744),(679924198342819,1359848396685639),(-2152720621883098,0)]⟩
def f18193 : AnnotatedLeaf := [⟨⟨14894014151420543,[0, 2, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22731057238270290,[0, 9, 7, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15594160827141347,[2, 10, 1, 3, 6, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18838361821095753,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t18193 : CornerProof.Search := .done
def cuts : List Cut := [c18104,c18105,c18111,c18113,c18116,c18123,c18143,c18145,c18146,c18147,c18148,c18150,c18151,c18152,c18155,c18181,c18190,c18193]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18104,t18104,c18104.box),(f18105,t18105,c18105.box),(f18111,t18111,c18111.box),(f18113,t18113,c18113.box),(f18116,t18116,c18116.box),(f18123,t18123,c18123.box),(f18143,t18143,c18143.box),(f18145,t18145,c18145.box),(f18146,t18146,c18146.box),(f18147,t18147,c18147.box),(f18148,t18148,c18148.box),(f18150,t18150,c18150.box),(f18151,t18151,c18151.box),(f18152,t18152,c18152.box),(f18155,t18155,c18155.box),(f18181,t18181,c18181.box),(f18190,t18190,c18190.box),(f18193,t18193,c18193.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18104 : FifthStrict.CornerKernel.rawCheck f18104 t18104 c18104.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18104 : StrictCut c18104 := physical c18104 f18104 t18104 check18104
theorem check18105 : FifthStrict.CornerKernel.rawCheck f18105 t18105 c18105.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18105 : StrictCut c18105 := physical c18105 f18105 t18105 check18105
theorem check18111 : FifthStrict.CornerKernel.rawCheck f18111 t18111 c18111.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18111 : StrictCut c18111 := physical c18111 f18111 t18111 check18111
theorem check18113 : FifthStrict.CornerKernel.rawCheck f18113 t18113 c18113.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18113 : StrictCut c18113 := physical c18113 f18113 t18113 check18113
theorem check18116 : FifthStrict.CornerKernel.rawCheck f18116 t18116 c18116.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18116 : StrictCut c18116 := physical c18116 f18116 t18116 check18116
theorem check18123 : FifthStrict.CornerKernel.rawCheck f18123 t18123 c18123.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18123 : StrictCut c18123 := physical c18123 f18123 t18123 check18123
theorem check18143 : FifthStrict.CornerKernel.rawCheck f18143 t18143 c18143.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18143 : StrictCut c18143 := physical c18143 f18143 t18143 check18143
theorem check18145 : FifthStrict.CornerKernel.rawCheck f18145 t18145 c18145.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18145 : StrictCut c18145 := physical c18145 f18145 t18145 check18145
theorem check18146 : FifthStrict.CornerKernel.rawCheck f18146 t18146 c18146.box = true := check_of_batch batchCheckOK 8 rfl
theorem area18146 : StrictCut c18146 := physical c18146 f18146 t18146 check18146
theorem check18147 : FifthStrict.CornerKernel.rawCheck f18147 t18147 c18147.box = true := check_of_batch batchCheckOK 9 rfl
theorem area18147 : StrictCut c18147 := physical c18147 f18147 t18147 check18147
theorem check18148 : FifthStrict.CornerKernel.rawCheck f18148 t18148 c18148.box = true := check_of_batch batchCheckOK 10 rfl
theorem area18148 : StrictCut c18148 := physical c18148 f18148 t18148 check18148
theorem check18150 : FifthStrict.CornerKernel.rawCheck f18150 t18150 c18150.box = true := check_of_batch batchCheckOK 11 rfl
theorem area18150 : StrictCut c18150 := physical c18150 f18150 t18150 check18150
theorem check18151 : FifthStrict.CornerKernel.rawCheck f18151 t18151 c18151.box = true := check_of_batch batchCheckOK 12 rfl
theorem area18151 : StrictCut c18151 := physical c18151 f18151 t18151 check18151
theorem check18152 : FifthStrict.CornerKernel.rawCheck f18152 t18152 c18152.box = true := check_of_batch batchCheckOK 13 rfl
theorem area18152 : StrictCut c18152 := physical c18152 f18152 t18152 check18152
theorem check18155 : FifthStrict.CornerKernel.rawCheck f18155 t18155 c18155.box = true := check_of_batch batchCheckOK 14 rfl
theorem area18155 : StrictCut c18155 := physical c18155 f18155 t18155 check18155
theorem check18181 : FifthStrict.CornerKernel.rawCheck f18181 t18181 c18181.box = true := check_of_batch batchCheckOK 15 rfl
theorem area18181 : StrictCut c18181 := physical c18181 f18181 t18181 check18181
theorem check18190 : FifthStrict.CornerKernel.rawCheck f18190 t18190 c18190.box = true := check_of_batch batchCheckOK 16 rfl
theorem area18190 : StrictCut c18190 := physical c18190 f18190 t18190 check18190
theorem check18193 : FifthStrict.CornerKernel.rawCheck f18193 t18193 c18193.box = true := check_of_batch batchCheckOK 17 rfl
theorem area18193 : StrictCut c18193 := physical c18193 f18193 t18193 check18193
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18104
  · exact area18105
  · exact area18111
  · exact area18113
  · exact area18116
  · exact area18123
  · exact area18143
  · exact area18145
  · exact area18146
  · exact area18147
  · exact area18148
  · exact area18150
  · exact area18151
  · exact area18152
  · exact area18155
  · exact area18181
  · exact area18190
  · exact area18193
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0496
