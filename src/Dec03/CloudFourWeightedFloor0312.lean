import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0312
def c20101 : Cut := ⟨20101,[(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-8159090380113836,-6799241983428197),(9687242798473936,10763603109415485),(-9518938776799475,-5439393586742557),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f20101 : AnnotatedLeaf := [⟨⟨50234444109849057,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨5908005305703849,[0, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨15915144622375029,[0, 5, 10, 1, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩]
def t20101 : CornerProof.Search := .done
def c20102 : Cut := ⟨20102,[(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,0),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f20102 : AnnotatedLeaf := [⟨⟨45867615560570071,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨4811525505700594,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21378452971657269,[0, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def t20102 : CornerProof.Search := .done
def c20104 : Cut := ⟨20104,[(0,4716158501352293),(122030601222490594,123799160660497704),(0,3537118876014220),(-13598483966856393,-12238635570170754),(9687242798473936,9956332876209323),(-12238635570170754,-10878787173485114),(10494513031680097,10763603109415485),(-5439393586742557,-2719696793371279),(2607783783783002,4305441243766194)]⟩
def f20104 : AnnotatedLeaf := [⟨⟨6327020791495152,[4, 7, 12, 9, 0, 2, 8, 10, 1, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4434074425417437,[4, 7, 0, 8, 5, 10, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨61296498821015346,[4, 7, 12, 9, 0, 2, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 6 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t20104 : CornerProof.Search := .done
def c20105 : Cut := ⟨20105,[(0,4716158501352293),(122030601222490594,123799160660497704),(0,3537118876014220),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f20105 : AnnotatedLeaf := [⟨⟨20992607541956663,[0, 8, 5, 10, 1, 11, 4, 7, 12, 9]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8868524198842217,[0, 2, 10, 1, 6, 4, 7, 12, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨42196462297129054,[4, 7, 12, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t20105 : CornerProof.Search := .done
def c20122 : Cut := ⟨20122,[(4716158501352293,5305678314021329),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(7534522176590839,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(390085226476203,2152720621883097)]⟩
def f20122 : AnnotatedLeaf := [⟨⟨8490911069520979,[7, 9, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨53671438348799921,[7, 0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨9895244619607034,[9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t20122 : CornerProof.Search := .done
def c20123 : Cut := ⟨20123,[(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(0,3537118876014220),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f20123 : AnnotatedLeaf := [⟨⟨54943275366312212,[4, 7, 9, 0, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13887859986695712,[0, 8, 5, 1, 11, 4, 7, 12, 9]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3226458684920011,[0, 8, 10, 1, 6, 4, 7, 12, 9]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t20123 : CornerProof.Search := .done
def c20128 : Cut := ⟨20128,[(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f20128 : AnnotatedLeaf := [⟨⟨8490911069520979,[7, 9, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨53671438348799921,[7, 0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨9895244619607034,[9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t20128 : CornerProof.Search := .done
def c20137 : Cut := ⟨20137,[(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-2719696793371279,0),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]⟩
def f20137 : AnnotatedLeaf := [⟨⟨33931297085753490,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25320260178797079,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨12806036773377366,[0, 9, 8, 10, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t20137 : CornerProof.Search := .done
def c20144 : Cut := ⟨20144,[(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f20144 : AnnotatedLeaf := [⟨⟨12595178094708691,[4, 12, 0, 2, 10, 1, 6]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨39655059914528830,[4, 12, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨19807356028690413,[0, 2, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩]
def t20144 : CornerProof.Search := .done
def c20147 : Cut := ⟨20147,[(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(5045245753114494,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f20147 : AnnotatedLeaf := [⟨⟨12595178094708691,[4, 12, 0, 2, 10, 1, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨39655059914528830,[4, 12, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨19807356028690413,[0, 2, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩]
def t20147 : CornerProof.Search := .done
def c20152 : Cut := ⟨20152,[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f20152 : AnnotatedLeaf := [⟨⟨18529446736114702,[0, 2, 8, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5812873212730313,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨47715274089082919,[0, 2, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t20152 : CornerProof.Search := .done
def c20153 : Cut := ⟨20153,[(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-19037877553598949,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f20153 : AnnotatedLeaf := [⟨⟨58794574272172711,[9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨6450716658860510,[9, 1, 6, 4, 0]⟩,.terminal⟩,⟨⟨6812303106894713,[9, 8, 5, 1, 4]⟩,.terminal⟩]
def t20153 : CornerProof.Search := .done
def c20157 : Cut := ⟨20157,[(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9149062643003162,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]⟩
def f20157 : AnnotatedLeaf := [⟨⟨9223716328039089,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7888085011528919,[0, 9, 2, 3, 10, 1, 6, 4, 7, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨54945792698359927,[0, 9, 2, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 8 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t20157 : CornerProof.Search := .done
def c20159 : Cut := ⟨20159,[(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f20159 : AnnotatedLeaf := [⟨⟨18145308062586479,[0, 2, 3, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11551675181957309,[0, 8, 5, 10, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨42360610793384147,[4, 7, 0, 9, 8, 5, 1, 6]⟩,(.rotate 7 .terminal)⟩]
def t20159 : CornerProof.Search := .done
def c20162 : Cut := ⟨20162,[(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f20162 : AnnotatedLeaf := [⟨⟨9223716328039089,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7888085011528919,[0, 9, 2, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨54945792698359927,[0, 9, 2, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 8 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t20162 : CornerProof.Search := .done
def c20165 : Cut := ⟨20165,[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(9418152720738549,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f20165 : AnnotatedLeaf := [⟨⟨11513074937637508,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨26674411521954094,[0, 2, 8, 10, 1, 6, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨33870107578336333,[4, 7, 12, 0, 2, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t20165 : CornerProof.Search := .done
def c20174 : Cut := ⟨20174,[(0,4716158501352293),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f20174 : AnnotatedLeaf := [⟨⟨37056140223618810,[0, 2, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨23538203244184330,[0, 2, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11463250570124794,[0, 9, 10, 1, 11, 6, 4, 7]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩]
def t20174 : CornerProof.Search := .done
def c20183 : Cut := ⟨20183,[(0,4716158501352293),(120262041784483484,122030601222490594),(0,3537118876014220),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f20183 : AnnotatedLeaf := [⟨⟨19306326947959417,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20233921256605525,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨32517345833362993,[0, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t20183 : CornerProof.Search := .done
def cuts : List Cut := [c20101,c20102,c20104,c20105,c20122,c20123,c20128,c20137,c20144,c20147,c20152,c20153,c20157,c20159,c20162,c20165,c20174,c20183]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20101,t20101,c20101.box),(f20102,t20102,c20102.box),(f20104,t20104,c20104.box),(f20105,t20105,c20105.box),(f20122,t20122,c20122.box),(f20123,t20123,c20123.box),(f20128,t20128,c20128.box),(f20137,t20137,c20137.box),(f20144,t20144,c20144.box),(f20147,t20147,c20147.box),(f20152,t20152,c20152.box),(f20153,t20153,c20153.box),(f20157,t20157,c20157.box),(f20159,t20159,c20159.box),(f20162,t20162,c20162.box),(f20165,t20165,c20165.box),(f20174,t20174,c20174.box),(f20183,t20183,c20183.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20101 : FifthStrict.CornerKernel.rawCheck f20101 t20101 c20101.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20101 : StrictCut c20101 := physical c20101 f20101 t20101 check20101
theorem check20102 : FifthStrict.CornerKernel.rawCheck f20102 t20102 c20102.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20102 : StrictCut c20102 := physical c20102 f20102 t20102 check20102
theorem check20104 : FifthStrict.CornerKernel.rawCheck f20104 t20104 c20104.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20104 : StrictCut c20104 := physical c20104 f20104 t20104 check20104
theorem check20105 : FifthStrict.CornerKernel.rawCheck f20105 t20105 c20105.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20105 : StrictCut c20105 := physical c20105 f20105 t20105 check20105
theorem check20122 : FifthStrict.CornerKernel.rawCheck f20122 t20122 c20122.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20122 : StrictCut c20122 := physical c20122 f20122 t20122 check20122
theorem check20123 : FifthStrict.CornerKernel.rawCheck f20123 t20123 c20123.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20123 : StrictCut c20123 := physical c20123 f20123 t20123 check20123
theorem check20128 : FifthStrict.CornerKernel.rawCheck f20128 t20128 c20128.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20128 : StrictCut c20128 := physical c20128 f20128 t20128 check20128
theorem check20137 : FifthStrict.CornerKernel.rawCheck f20137 t20137 c20137.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20137 : StrictCut c20137 := physical c20137 f20137 t20137 check20137
theorem check20144 : FifthStrict.CornerKernel.rawCheck f20144 t20144 c20144.box = true := check_of_batch batchCheckOK 8 rfl
theorem area20144 : StrictCut c20144 := physical c20144 f20144 t20144 check20144
theorem check20147 : FifthStrict.CornerKernel.rawCheck f20147 t20147 c20147.box = true := check_of_batch batchCheckOK 9 rfl
theorem area20147 : StrictCut c20147 := physical c20147 f20147 t20147 check20147
theorem check20152 : FifthStrict.CornerKernel.rawCheck f20152 t20152 c20152.box = true := check_of_batch batchCheckOK 10 rfl
theorem area20152 : StrictCut c20152 := physical c20152 f20152 t20152 check20152
theorem check20153 : FifthStrict.CornerKernel.rawCheck f20153 t20153 c20153.box = true := check_of_batch batchCheckOK 11 rfl
theorem area20153 : StrictCut c20153 := physical c20153 f20153 t20153 check20153
theorem check20157 : FifthStrict.CornerKernel.rawCheck f20157 t20157 c20157.box = true := check_of_batch batchCheckOK 12 rfl
theorem area20157 : StrictCut c20157 := physical c20157 f20157 t20157 check20157
theorem check20159 : FifthStrict.CornerKernel.rawCheck f20159 t20159 c20159.box = true := check_of_batch batchCheckOK 13 rfl
theorem area20159 : StrictCut c20159 := physical c20159 f20159 t20159 check20159
theorem check20162 : FifthStrict.CornerKernel.rawCheck f20162 t20162 c20162.box = true := check_of_batch batchCheckOK 14 rfl
theorem area20162 : StrictCut c20162 := physical c20162 f20162 t20162 check20162
theorem check20165 : FifthStrict.CornerKernel.rawCheck f20165 t20165 c20165.box = true := check_of_batch batchCheckOK 15 rfl
theorem area20165 : StrictCut c20165 := physical c20165 f20165 t20165 check20165
theorem check20174 : FifthStrict.CornerKernel.rawCheck f20174 t20174 c20174.box = true := check_of_batch batchCheckOK 16 rfl
theorem area20174 : StrictCut c20174 := physical c20174 f20174 t20174 check20174
theorem check20183 : FifthStrict.CornerKernel.rawCheck f20183 t20183 c20183.box = true := check_of_batch batchCheckOK 17 rfl
theorem area20183 : StrictCut c20183 := physical c20183 f20183 t20183 check20183
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20101
  · exact area20102
  · exact area20104
  · exact area20105
  · exact area20122
  · exact area20123
  · exact area20128
  · exact area20137
  · exact area20144
  · exact area20147
  · exact area20152
  · exact area20153
  · exact area20157
  · exact area20159
  · exact area20162
  · exact area20165
  · exact area20174
  · exact area20183
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0312
