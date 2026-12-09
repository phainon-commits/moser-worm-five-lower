import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0297
def c18106 : Cut := ⟨18106,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f18106 : AnnotatedLeaf := [⟨⟨9037495870154238,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1566986993975714,[9, 2, 3, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨61453111173797982,[7, 0, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t18106 : CornerProof.Search := .done
def c18107 : Cut := ⟨18107,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f18107 : AnnotatedLeaf := [⟨⟨9037495870154238,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1566986993975714,[9, 2, 3, 10, 1, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨61453111173797982,[7, 0, 2, 3, 10, 1, 11, 6, 4]⟩,.terminal⟩]
def t18107 : CornerProof.Search := .done
def c18109 : Cut := ⟨18109,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f18109 : AnnotatedLeaf := [⟨⟨10447022393465491,[9, 2, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨24134426800458972,[4, 7, 0, 2, 3, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨37476144844003471,[9, 2, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩]
def t18109 : CornerProof.Search := .done
def c18110 : Cut := ⟨18110,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(7534522176590839,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(0,2152720621883097)]⟩
def f18110 : AnnotatedLeaf := [⟨⟨21024966352628715,[7, 0, 9, 8, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨239851627850735,[7, 0, 9, 8, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨50792776057448484,[7, 0, 9, 2, 3, 10, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t18110 : CornerProof.Search := .done
def c18114 : Cut := ⟨18114,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f18114 : AnnotatedLeaf := [⟨⟨397246382229286,[9, 8, 3, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨51851309082187449,[4, 7, 12, 9, 8, 5, 1, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨19809038573511199,[9, 2, 3, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def t18114 : CornerProof.Search := .done
def c18115 : Cut := ⟨18115,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]⟩
def f18115 : AnnotatedLeaf := [⟨⟨18389356973472181,[4, 7, 0, 9, 2, 3, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨17938163016141737,[4, 7, 0, 9, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨35730074048314017,[0, 9, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t18115 : CornerProof.Search := .done
def c18119 : Cut := ⟨18119,[(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(7534522176590839,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(162254966798963,2152720621883097)]⟩
def f18119 : AnnotatedLeaf := [⟨⟨1644173645913088,[7, 0, 9, 5, 1, 11, 4]⟩,.terminal⟩,⟨⟨42984066096440754,[7, 0, 9, 5, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨27429354295574092,[7, 0, 9, 2, 3, 1, 11, 6, 4]⟩,.terminal⟩]
def t18119 : CornerProof.Search := .done
def c18131 : Cut := ⟨18131,[(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(181228451885090,2152720621883097)]⟩
def f18131 : AnnotatedLeaf := [⟨⟨27523991136609168,[9, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨7031174655046825,[0, 9, 8, 3, 10, 1, 6, 4, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨37502428246271942,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩]
def t18131 : CornerProof.Search := .done
def c18134 : Cut := ⟨18134,[(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(0,2719696793371278),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]⟩
def f18134 : AnnotatedLeaf := [⟨⟨2591703843443062,[0, 2, 10, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26479909412728871,[0, 9, 10, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨42985980781756002,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t18134 : CornerProof.Search := .done
def c18156 : Cut := ⟨18156,[(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(8341792409797000,8610882487532388),(-14958332363542032,-13598483966856393),(10225422953944710,10494513031680097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f18156 : AnnotatedLeaf := [⟨⟨10447022393465491,[9, 2, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨24134426800458972,[4, 7, 0, 2, 3, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨37476144844003471,[9, 2, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t18156 : CornerProof.Search := .done
def c18157 : Cut := ⟨18157,[(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(8341792409797000,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4283715879163759)]⟩
def f18157 : AnnotatedLeaf := [⟨⟨397246382229286,[9, 8, 3, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨51851309082187449,[4, 7, 12, 9, 8, 5, 1, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨19809038573511199,[9, 2, 3, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t18157 : CornerProof.Search := .done
def c18165 : Cut := ⟨18165,[(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f18165 : AnnotatedLeaf := [⟨⟨174139641956421,[2, 10, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24649804546469226,[0, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨47233649849502287,[2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 3 5 true (.side 2 true) .terminal .terminal))⟩]
def t18165 : CornerProof.Search := .done
def c18176 : Cut := ⟨18176,[(16506554754733027,18864634005409174),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f18176 : AnnotatedLeaf := [⟨⟨36698716507433,[0, 2, 3, 1, 11, 4]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨51902889545169756,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨20118005776250745,[0, 8, 1, 3, 4]⟩,.terminal⟩]
def t18176 : CornerProof.Search := .done
def c18188 : Cut := ⟨18188,[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-5745806255597859,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f18188 : AnnotatedLeaf := [⟨⟨25585832404791534,[0, 2, 10, 3, 6]⟩,.terminal⟩,⟨⟨8353684867174614,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨38118076765961786,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t18188 : CornerProof.Search := .done
def c18216 : Cut := ⟨18216,[(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-7489552473303650,-6458161865649292),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f18216 : AnnotatedLeaf := [⟨⟨29918456727390190,[0, 7, 2, 8, 10, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨17535899191581995,[0, 7, 2, 8, 1, 3, 6, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨24603238118955750,[0, 9, 2, 10, 1, 3, 6]⟩,(.rotate 3 .terminal)⟩]
def t18216 : CornerProof.Search := .done
def c18218 : Cut := ⟨18218,[(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f18218 : AnnotatedLeaf := [⟨⟨29918456727390190,[0, 7, 2, 8, 10, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨17535899191581995,[0, 7, 2, 8, 1, 3, 6, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨24603238118955750,[0, 9, 2, 10, 1, 3, 6]⟩,(.rotate 3 .terminal)⟩]
def t18218 : CornerProof.Search := .done
def c18219 : Cut := ⟨18219,[(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f18219 : AnnotatedLeaf := [⟨⟨29918456727390190,[0, 7, 2, 8, 10, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨17535899191581995,[0, 7, 2, 8, 1, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 5 true (.side 6 true) .terminal .terminal))⟩,⟨⟨24603238118955750,[0, 9, 2, 10, 1, 3, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t18219 : CornerProof.Search := .done
def c18231 : Cut := ⟨18231,[(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f18231 : AnnotatedLeaf := [⟨⟨35068590523192609,[0, 9, 8, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25259334834519664,[0, 9, 7, 8, 10, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11729668680215661,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t18231 : CornerProof.Search := .done
def cuts : List Cut := [c18106,c18107,c18109,c18110,c18114,c18115,c18119,c18131,c18134,c18156,c18157,c18165,c18176,c18188,c18216,c18218,c18219,c18231]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18106,t18106,c18106.box),(f18107,t18107,c18107.box),(f18109,t18109,c18109.box),(f18110,t18110,c18110.box),(f18114,t18114,c18114.box),(f18115,t18115,c18115.box),(f18119,t18119,c18119.box),(f18131,t18131,c18131.box),(f18134,t18134,c18134.box),(f18156,t18156,c18156.box),(f18157,t18157,c18157.box),(f18165,t18165,c18165.box),(f18176,t18176,c18176.box),(f18188,t18188,c18188.box),(f18216,t18216,c18216.box),(f18218,t18218,c18218.box),(f18219,t18219,c18219.box),(f18231,t18231,c18231.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18106 : FifthStrict.CornerKernel.rawCheck f18106 t18106 c18106.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18106 : StrictCut c18106 := physical c18106 f18106 t18106 check18106
theorem check18107 : FifthStrict.CornerKernel.rawCheck f18107 t18107 c18107.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18107 : StrictCut c18107 := physical c18107 f18107 t18107 check18107
theorem check18109 : FifthStrict.CornerKernel.rawCheck f18109 t18109 c18109.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18109 : StrictCut c18109 := physical c18109 f18109 t18109 check18109
theorem check18110 : FifthStrict.CornerKernel.rawCheck f18110 t18110 c18110.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18110 : StrictCut c18110 := physical c18110 f18110 t18110 check18110
theorem check18114 : FifthStrict.CornerKernel.rawCheck f18114 t18114 c18114.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18114 : StrictCut c18114 := physical c18114 f18114 t18114 check18114
theorem check18115 : FifthStrict.CornerKernel.rawCheck f18115 t18115 c18115.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18115 : StrictCut c18115 := physical c18115 f18115 t18115 check18115
theorem check18119 : FifthStrict.CornerKernel.rawCheck f18119 t18119 c18119.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18119 : StrictCut c18119 := physical c18119 f18119 t18119 check18119
theorem check18131 : FifthStrict.CornerKernel.rawCheck f18131 t18131 c18131.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18131 : StrictCut c18131 := physical c18131 f18131 t18131 check18131
theorem check18134 : FifthStrict.CornerKernel.rawCheck f18134 t18134 c18134.box = true := check_of_batch batchCheckOK 8 rfl
theorem area18134 : StrictCut c18134 := physical c18134 f18134 t18134 check18134
theorem check18156 : FifthStrict.CornerKernel.rawCheck f18156 t18156 c18156.box = true := check_of_batch batchCheckOK 9 rfl
theorem area18156 : StrictCut c18156 := physical c18156 f18156 t18156 check18156
theorem check18157 : FifthStrict.CornerKernel.rawCheck f18157 t18157 c18157.box = true := check_of_batch batchCheckOK 10 rfl
theorem area18157 : StrictCut c18157 := physical c18157 f18157 t18157 check18157
theorem check18165 : FifthStrict.CornerKernel.rawCheck f18165 t18165 c18165.box = true := check_of_batch batchCheckOK 11 rfl
theorem area18165 : StrictCut c18165 := physical c18165 f18165 t18165 check18165
theorem check18176 : FifthStrict.CornerKernel.rawCheck f18176 t18176 c18176.box = true := check_of_batch batchCheckOK 12 rfl
theorem area18176 : StrictCut c18176 := physical c18176 f18176 t18176 check18176
theorem check18188 : FifthStrict.CornerKernel.rawCheck f18188 t18188 c18188.box = true := check_of_batch batchCheckOK 13 rfl
theorem area18188 : StrictCut c18188 := physical c18188 f18188 t18188 check18188
theorem check18216 : FifthStrict.CornerKernel.rawCheck f18216 t18216 c18216.box = true := check_of_batch batchCheckOK 14 rfl
theorem area18216 : StrictCut c18216 := physical c18216 f18216 t18216 check18216
theorem check18218 : FifthStrict.CornerKernel.rawCheck f18218 t18218 c18218.box = true := check_of_batch batchCheckOK 15 rfl
theorem area18218 : StrictCut c18218 := physical c18218 f18218 t18218 check18218
theorem check18219 : FifthStrict.CornerKernel.rawCheck f18219 t18219 c18219.box = true := check_of_batch batchCheckOK 16 rfl
theorem area18219 : StrictCut c18219 := physical c18219 f18219 t18219 check18219
theorem check18231 : FifthStrict.CornerKernel.rawCheck f18231 t18231 c18231.box = true := check_of_batch batchCheckOK 17 rfl
theorem area18231 : StrictCut c18231 := physical c18231 f18231 t18231 check18231
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18106
  · exact area18107
  · exact area18109
  · exact area18110
  · exact area18114
  · exact area18115
  · exact area18119
  · exact area18131
  · exact area18134
  · exact area18156
  · exact area18157
  · exact area18165
  · exact area18176
  · exact area18188
  · exact area18216
  · exact area18218
  · exact area18219
  · exact area18231
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0297
