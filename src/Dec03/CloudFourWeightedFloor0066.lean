import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0066
def c9850 : Cut := ⟨9850,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-7534522176590841,-7265432098855454),(-14958332363542032,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f9850 : AnnotatedLeaf := [⟨⟨42242197900583273,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨29815396137344662,[6, 2, 1, 11, 3, 5, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩]
def t9850 : CornerProof.Search := .done
def c9880 : Cut := ⟨9880,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f9880 : AnnotatedLeaf := [⟨⟨16133749636517969,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨55923844401409966,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t9880 : CornerProof.Search := .done
def c9884 : Cut := ⟨9884,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(-7534522176590841,-6996342021120067),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f9884 : AnnotatedLeaf := [⟨⟨22769647322469333,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨49287946715458602,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t9884 : CornerProof.Search := .done
def c9899 : Cut := ⟨9899,[(56593902016227524,61310060517579817),(88427971900355503,91965090776369723),(0,3537118876014220),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]⟩
def f9899 : AnnotatedLeaf := [⟨⟨35176963631416178,[0, 2, 5, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨36880630406511757,[0, 8, 2, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t9899 : CornerProof.Search := .done
def c9980 : Cut := ⟨9980,[(0,1179039625338073),(123799160660497704,125567720098504814),(0,3537118876014220),(-12918559768513574,-12238635570170754),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(9418152720738549,9687242798473936),(-4079545190056918,-2719696793371279),(3182753664465781,4305441243766194)]⟩
def f9980 : AnnotatedLeaf := [⟨⟨3507880411068673,[4, 7, 12, 9, 2, 8, 5, 10, 1, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨68549713626859262,[0, 2, 8, 5, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 8 true (.side 5 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t9980 : CornerProof.Search := .done
def c9982 : Cut := ⟨9982,[(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f9982 : AnnotatedLeaf := [⟨⟨30432551704111381,[4, 7, 12, 0, 2, 8, 5, 10, 1, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨41625042333816554,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t9982 : CornerProof.Search := .done
def c9984 : Cut := ⟨9984,[(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f9984 : AnnotatedLeaf := [⟨⟨53361370432758013,[4, 7, 12, 0, 2, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18696223605169922,[4, 7, 12, 0, 2, 8, 5, 10, 1, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t9984 : CornerProof.Search := .done
def c9990 : Cut := ⟨9990,[(0,2358079250676146),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f9990 : AnnotatedLeaf := [⟨⟨53361370432758013,[4, 7, 12, 0, 2, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18696223605169922,[4, 7, 12, 0, 2, 8, 5, 10, 1, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩]
def t9990 : CornerProof.Search := .done
def c10008 : Cut := ⟨10008,[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f10008 : AnnotatedLeaf := [⟨⟨3507880411068673,[4, 7, 12, 9, 2, 8, 5, 10, 1, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨68549713626859262,[0, 2, 8, 5, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 8 true (.side 5 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t10008 : CornerProof.Search := .done
def c10012 : Cut := ⟨10012,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f10012 : AnnotatedLeaf := [⟨⟨3507880411068673,[4, 7, 12, 9, 2, 8, 5, 10, 1, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨68549713626859262,[0, 2, 8, 5, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 8 true (.side 5 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t10012 : CornerProof.Search := .done
def c10014 : Cut := ⟨10014,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f10014 : AnnotatedLeaf := [⟨⟨3507880411068673,[4, 7, 12, 9, 2, 8, 5, 10, 1, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨68549713626859262,[0, 2, 8, 5, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 8 true (.side 5 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t10014 : CornerProof.Search := .done
def c10019 : Cut := ⟨10019,[(0,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-10878787173485114),(7534522176590839,8072702332061613),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f10019 : AnnotatedLeaf := [⟨⟨44949670123126017,[7, 9, 0, 8, 3, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27107923914801918,[0, 8, 3, 10, 1, 4, 7, 9]⟩,(.rotate 5 .terminal)⟩]
def t10019 : CornerProof.Search := .done
def c10023 : Cut := ⟨10023,[(0,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-10878787173485114),(7534522176590839,8072702332061613),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,6458161865649291)]⟩
def f10023 : AnnotatedLeaf := [⟨⟨29361145713047910,[0, 2, 8, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩,⟨⟨42696448324880025,[0, 2, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t10023 : CornerProof.Search := .done
def c10037 : Cut := ⟨10037,[(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-12918559768513574,-12238635570170754),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(9418152720738549,9687242798473936),(-5439393586742557,-4079545190056918),(3206776945742085,4305441243766194)]⟩
def f10037 : AnnotatedLeaf := [⟨⟨3507880411068673,[4, 7, 12, 9, 2, 8, 5, 10, 1, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨68549713626859262,[0, 2, 8, 5, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 8 true (.side 5 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t10037 : CornerProof.Search := .done
def c10038 : Cut := ⟨10038,[(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-12918559768513574,-12238635570170754),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(9418152720738549,9687242798473936),(-4079545190056918,-2719696793371279),(3099317455753323,4305441243766194)]⟩
def f10038 : AnnotatedLeaf := [⟨⟨3507880411068673,[4, 7, 12, 9, 2, 8, 5, 10, 1, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨68549713626859262,[0, 2, 8, 5, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 8 true (.side 5 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t10038 : CornerProof.Search := .done
def c10042 : Cut := ⟨10042,[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(-14958332363542032,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f10042 : AnnotatedLeaf := [⟨⟨9086208677221323,[7, 9, 0, 2, 3, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨62971385360706612,[7, 9, 0, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩]
def t10042 : CornerProof.Search := .done
def c10062 : Cut := ⟨10062,[(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(0,339962099171409),(8610882487532388,9687242798473936),(-4249526239642623,-4079545190056918),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]⟩
def f10062 : AnnotatedLeaf := [⟨⟨31245512325518718,[7, 12, 0, 8, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨40812081712409217,[7, 12, 0, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩]
def t10062 : CornerProof.Search := .done
def c10081 : Cut := ⟨10081,[(4716158501352293,7074237752028440),(129104838974519034,130873398412526144),(0,3537118876014220),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f10081 : AnnotatedLeaf := [⟨⟨8636642861228165,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨63420951176699770,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t10081 : CornerProof.Search := .done
def cuts : List Cut := [c9850,c9880,c9884,c9899,c9980,c9982,c9984,c9990,c10008,c10012,c10014,c10019,c10023,c10037,c10038,c10042,c10062,c10081]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9850,t9850,c9850.box),(f9880,t9880,c9880.box),(f9884,t9884,c9884.box),(f9899,t9899,c9899.box),(f9980,t9980,c9980.box),(f9982,t9982,c9982.box),(f9984,t9984,c9984.box),(f9990,t9990,c9990.box),(f10008,t10008,c10008.box),(f10012,t10012,c10012.box),(f10014,t10014,c10014.box),(f10019,t10019,c10019.box),(f10023,t10023,c10023.box),(f10037,t10037,c10037.box),(f10038,t10038,c10038.box),(f10042,t10042,c10042.box),(f10062,t10062,c10062.box),(f10081,t10081,c10081.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9850 : FifthStrict.CornerKernel.rawCheck f9850 t9850 c9850.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9850 : StrictCut c9850 := physical c9850 f9850 t9850 check9850
theorem check9880 : FifthStrict.CornerKernel.rawCheck f9880 t9880 c9880.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9880 : StrictCut c9880 := physical c9880 f9880 t9880 check9880
theorem check9884 : FifthStrict.CornerKernel.rawCheck f9884 t9884 c9884.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9884 : StrictCut c9884 := physical c9884 f9884 t9884 check9884
theorem check9899 : FifthStrict.CornerKernel.rawCheck f9899 t9899 c9899.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9899 : StrictCut c9899 := physical c9899 f9899 t9899 check9899
theorem check9980 : FifthStrict.CornerKernel.rawCheck f9980 t9980 c9980.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9980 : StrictCut c9980 := physical c9980 f9980 t9980 check9980
theorem check9982 : FifthStrict.CornerKernel.rawCheck f9982 t9982 c9982.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9982 : StrictCut c9982 := physical c9982 f9982 t9982 check9982
theorem check9984 : FifthStrict.CornerKernel.rawCheck f9984 t9984 c9984.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9984 : StrictCut c9984 := physical c9984 f9984 t9984 check9984
theorem check9990 : FifthStrict.CornerKernel.rawCheck f9990 t9990 c9990.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9990 : StrictCut c9990 := physical c9990 f9990 t9990 check9990
theorem check10008 : FifthStrict.CornerKernel.rawCheck f10008 t10008 c10008.box = true := check_of_batch batchCheckOK 8 rfl
theorem area10008 : StrictCut c10008 := physical c10008 f10008 t10008 check10008
theorem check10012 : FifthStrict.CornerKernel.rawCheck f10012 t10012 c10012.box = true := check_of_batch batchCheckOK 9 rfl
theorem area10012 : StrictCut c10012 := physical c10012 f10012 t10012 check10012
theorem check10014 : FifthStrict.CornerKernel.rawCheck f10014 t10014 c10014.box = true := check_of_batch batchCheckOK 10 rfl
theorem area10014 : StrictCut c10014 := physical c10014 f10014 t10014 check10014
theorem check10019 : FifthStrict.CornerKernel.rawCheck f10019 t10019 c10019.box = true := check_of_batch batchCheckOK 11 rfl
theorem area10019 : StrictCut c10019 := physical c10019 f10019 t10019 check10019
theorem check10023 : FifthStrict.CornerKernel.rawCheck f10023 t10023 c10023.box = true := check_of_batch batchCheckOK 12 rfl
theorem area10023 : StrictCut c10023 := physical c10023 f10023 t10023 check10023
theorem check10037 : FifthStrict.CornerKernel.rawCheck f10037 t10037 c10037.box = true := check_of_batch batchCheckOK 13 rfl
theorem area10037 : StrictCut c10037 := physical c10037 f10037 t10037 check10037
theorem check10038 : FifthStrict.CornerKernel.rawCheck f10038 t10038 c10038.box = true := check_of_batch batchCheckOK 14 rfl
theorem area10038 : StrictCut c10038 := physical c10038 f10038 t10038 check10038
theorem check10042 : FifthStrict.CornerKernel.rawCheck f10042 t10042 c10042.box = true := check_of_batch batchCheckOK 15 rfl
theorem area10042 : StrictCut c10042 := physical c10042 f10042 t10042 check10042
theorem check10062 : FifthStrict.CornerKernel.rawCheck f10062 t10062 c10062.box = true := check_of_batch batchCheckOK 16 rfl
theorem area10062 : StrictCut c10062 := physical c10062 f10062 t10062 check10062
theorem check10081 : FifthStrict.CornerKernel.rawCheck f10081 t10081 c10081.box = true := check_of_batch batchCheckOK 17 rfl
theorem area10081 : StrictCut c10081 := physical c10081 f10081 t10081 check10081
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9850
  · exact area9880
  · exact area9884
  · exact area9899
  · exact area9980
  · exact area9982
  · exact area9984
  · exact area9990
  · exact area10008
  · exact area10012
  · exact area10014
  · exact area10019
  · exact area10023
  · exact area10037
  · exact area10038
  · exact area10042
  · exact area10062
  · exact area10081
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0066
