import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0344
def c29308 : Cut := ⟨29308,[(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(3537118876014220,10611356628042660),(679924198342819,1359848396685639),(3229080932824645,4305441243766194),(-4759469388399738,-4079545190056918),(4305441243766194,5381801554707742),(-4079545190056918,-1359848396685640),(0,2152720621883097)]⟩
def f29308 : AnnotatedLeaf := [⟨⟨16169424630750207,[0, 9, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨25640161236622746,[0, 9, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨30248008170554981,[0, 9, 8, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩]
def t29308 : CornerProof.Search := .done
def c29309 : Cut := ⟨29309,[(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194),(-2719696793371279,0),(4036351166030806,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f29309 : AnnotatedLeaf := [⟨⟨49634410724462442,[9, 2, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨10798542755900566,[0, 8, 3, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨11624640557564927,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) .terminal)⟩]
def t29309 : CornerProof.Search := .done
def c29315 : Cut := ⟨29315,[(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-4305441243766195,0)]⟩
def f29315 : AnnotatedLeaf := [⟨⟨5991568263724218,[0, 9, 2, 1, 6, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20664290157147365,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨45401735617056351,[0, 9, 8, 1, 6, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩]
def t29315 : CornerProof.Search := .done
def c29330 : Cut := ⟨29330,[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,4305441243766194)]⟩
def f29330 : AnnotatedLeaf := [⟨⟨20887541228781089,[9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14584613398255676,[9, 8, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨36585439410891169,[9, 8, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def t29330 : CornerProof.Search := .done
def c29333 : Cut := ⟨29333,[(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(0,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,5381801554707742)]⟩
def f29333 : AnnotatedLeaf := [⟨⟨26763795076248066,[4, 12, 0, 2, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨27310375201628623,[0, 8, 1, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17983423760051246,[0, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t29333 : CornerProof.Search := .done
def c29334 : Cut := ⟨29334,[(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,5381801554707742)]⟩
def f29334 : AnnotatedLeaf := [⟨⟨26763795076248066,[4, 12, 0, 2, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨27310375201628623,[0, 8, 1, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17983423760051246,[0, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t29334 : CornerProof.Search := .done
def c29339 : Cut := ⟨29339,[(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f29339 : AnnotatedLeaf := [⟨⟨25364165014959576,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12360100570453493,[0, 9, 2, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨34333328452514866,[0, 8, 1, 4, 12]⟩,.terminal⟩]
def t29339 : CornerProof.Search := .done
def c29350 : Cut := ⟨29350,[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]⟩
def f29350 : AnnotatedLeaf := [⟨⟨39607188451929733,[0, 9, 2, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8244936122713326,[0, 9, 8, 1, 4, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24205469463284876,[0, 8, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t29350 : CornerProof.Search := .done
def c29360 : Cut := ⟨29360,[(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f29360 : AnnotatedLeaf := [⟨⟨20080413361300333,[0, 2, 3, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23918135819972830,[0, 8, 3, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨28059044856654771,[0, 8, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t29360 : CornerProof.Search := .done
def c29361 : Cut := ⟨29361,[(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(0,7074237752028440),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]⟩
def f29361 : AnnotatedLeaf := [⟨⟨19589074048741545,[0, 8, 10, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19158562350282243,[0, 8, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨33309957638904146,[0, 2, 10, 1, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t29361 : CornerProof.Search := .done
def c29362 : Cut := ⟨29362,[(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,21222713256085320),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
def f29362 : AnnotatedLeaf := [⟨⟨9677877915000269,[9, 8, 1, 11, 4, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨4272137741283476,[9, 2, 1, 11, 4, 7, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨58107578381644190,[9, 2, 1, 4, 0]⟩,.terminal⟩]
def t29362 : CornerProof.Search := .done
def c29365 : Cut := ⟨29365,[(58951981266903670,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(9518938776799473,10198862975142293),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f29365 : AnnotatedLeaf := [⟨⟨34286311953269028,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16647622675849523,[0, 9, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21123659408809383,[2, 8, 1, 3, 4, 12, 0, 9]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t29365 : CornerProof.Search := .done
def c29383 : Cut := ⟨29383,[(1179039625338073,2358079250676146),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(13598483966856391,14958332363542030),(9687242798473936,10225422953944710),(1359848396685639,4079545190056917),(0,4305441243766194)]⟩
def f29383 : AnnotatedLeaf := [⟨⟨1592984076867906,[0, 9, 2, 5, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨45055426603937287,[0, 9, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨25409183357122742,[0, 9, 8, 10, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t29383 : CornerProof.Search := .done
def c29385 : Cut := ⟨29385,[(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f29385 : AnnotatedLeaf := [⟨⟨36146486165290324,[0, 9, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨15905516070486899,[0, 9, 2, 8, 5, 3, 1, 11, 6, 4, 12]⟩,(.cut 4 9 true (.side 3 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20005591802150712,[0, 9, 2, 8, 3, 1, 6, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t29385 : CornerProof.Search := .done
def c29388 : Cut := ⟨29388,[(4716158501352293,7074237752028440),(123799160660497704,134410517288540364),(0,3537118876014220),(10878787173485113,13598483966856391),(5381801554707742,6458161865649291),(6799241983428195,9518938776799473),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]⟩
def f29388 : AnnotatedLeaf := [⟨⟨42886468235583307,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22319040994818267,[0, 8, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨6852084807526360,[0, 8, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t29388 : CornerProof.Search := .done
def c29392 : Cut := ⟨29392,[(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,14148475504056880),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]⟩
def f29392 : AnnotatedLeaf := [⟨⟨51422530605672605,[0, 9, 2, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨11037459713901427,[0, 9, 2, 3, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9597603718353903,[0, 9, 8, 5, 3, 1, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t29392 : CornerProof.Search := .done
def c29395 : Cut := ⟨29395,[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]⟩
def f29395 : AnnotatedLeaf := [⟨⟨29105729975827371,[0, 9, 2, 10, 1, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19366740611201154,[0, 9, 8, 10, 1, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨23585123450899410,[0, 9, 2, 5, 1, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t29395 : CornerProof.Search := .done
def c29418 : Cut := ⟨29418,[(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,4421398595017775),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
def f29418 : AnnotatedLeaf := [⟨⟨29449142951290186,[0, 9, 7, 8, 10, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨40497207968804388,[0, 2, 10, 1, 3, 6, 12]⟩,.terminal⟩,⟨⟨2111243117833361,[0, 7, 8, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩]
def t29418 : CornerProof.Search := .done
def cuts : List Cut := [c29308,c29309,c29315,c29330,c29333,c29334,c29339,c29350,c29360,c29361,c29362,c29365,c29383,c29385,c29388,c29392,c29395,c29418]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29308,t29308,c29308.box),(f29309,t29309,c29309.box),(f29315,t29315,c29315.box),(f29330,t29330,c29330.box),(f29333,t29333,c29333.box),(f29334,t29334,c29334.box),(f29339,t29339,c29339.box),(f29350,t29350,c29350.box),(f29360,t29360,c29360.box),(f29361,t29361,c29361.box),(f29362,t29362,c29362.box),(f29365,t29365,c29365.box),(f29383,t29383,c29383.box),(f29385,t29385,c29385.box),(f29388,t29388,c29388.box),(f29392,t29392,c29392.box),(f29395,t29395,c29395.box),(f29418,t29418,c29418.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29308 : FifthStrict.CornerKernel.rawCheck f29308 t29308 c29308.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29308 : StrictCut c29308 := physical c29308 f29308 t29308 check29308
theorem check29309 : FifthStrict.CornerKernel.rawCheck f29309 t29309 c29309.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29309 : StrictCut c29309 := physical c29309 f29309 t29309 check29309
theorem check29315 : FifthStrict.CornerKernel.rawCheck f29315 t29315 c29315.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29315 : StrictCut c29315 := physical c29315 f29315 t29315 check29315
theorem check29330 : FifthStrict.CornerKernel.rawCheck f29330 t29330 c29330.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29330 : StrictCut c29330 := physical c29330 f29330 t29330 check29330
theorem check29333 : FifthStrict.CornerKernel.rawCheck f29333 t29333 c29333.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29333 : StrictCut c29333 := physical c29333 f29333 t29333 check29333
theorem check29334 : FifthStrict.CornerKernel.rawCheck f29334 t29334 c29334.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29334 : StrictCut c29334 := physical c29334 f29334 t29334 check29334
theorem check29339 : FifthStrict.CornerKernel.rawCheck f29339 t29339 c29339.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29339 : StrictCut c29339 := physical c29339 f29339 t29339 check29339
theorem check29350 : FifthStrict.CornerKernel.rawCheck f29350 t29350 c29350.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29350 : StrictCut c29350 := physical c29350 f29350 t29350 check29350
theorem check29360 : FifthStrict.CornerKernel.rawCheck f29360 t29360 c29360.box = true := check_of_batch batchCheckOK 8 rfl
theorem area29360 : StrictCut c29360 := physical c29360 f29360 t29360 check29360
theorem check29361 : FifthStrict.CornerKernel.rawCheck f29361 t29361 c29361.box = true := check_of_batch batchCheckOK 9 rfl
theorem area29361 : StrictCut c29361 := physical c29361 f29361 t29361 check29361
theorem check29362 : FifthStrict.CornerKernel.rawCheck f29362 t29362 c29362.box = true := check_of_batch batchCheckOK 10 rfl
theorem area29362 : StrictCut c29362 := physical c29362 f29362 t29362 check29362
theorem check29365 : FifthStrict.CornerKernel.rawCheck f29365 t29365 c29365.box = true := check_of_batch batchCheckOK 11 rfl
theorem area29365 : StrictCut c29365 := physical c29365 f29365 t29365 check29365
theorem check29383 : FifthStrict.CornerKernel.rawCheck f29383 t29383 c29383.box = true := check_of_batch batchCheckOK 12 rfl
theorem area29383 : StrictCut c29383 := physical c29383 f29383 t29383 check29383
theorem check29385 : FifthStrict.CornerKernel.rawCheck f29385 t29385 c29385.box = true := check_of_batch batchCheckOK 13 rfl
theorem area29385 : StrictCut c29385 := physical c29385 f29385 t29385 check29385
theorem check29388 : FifthStrict.CornerKernel.rawCheck f29388 t29388 c29388.box = true := check_of_batch batchCheckOK 14 rfl
theorem area29388 : StrictCut c29388 := physical c29388 f29388 t29388 check29388
theorem check29392 : FifthStrict.CornerKernel.rawCheck f29392 t29392 c29392.box = true := check_of_batch batchCheckOK 15 rfl
theorem area29392 : StrictCut c29392 := physical c29392 f29392 t29392 check29392
theorem check29395 : FifthStrict.CornerKernel.rawCheck f29395 t29395 c29395.box = true := check_of_batch batchCheckOK 16 rfl
theorem area29395 : StrictCut c29395 := physical c29395 f29395 t29395 check29395
theorem check29418 : FifthStrict.CornerKernel.rawCheck f29418 t29418 c29418.box = true := check_of_batch batchCheckOK 17 rfl
theorem area29418 : StrictCut c29418 := physical c29418 f29418 t29418 check29418
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29308
  · exact area29309
  · exact area29315
  · exact area29330
  · exact area29333
  · exact area29334
  · exact area29339
  · exact area29350
  · exact area29360
  · exact area29361
  · exact area29362
  · exact area29365
  · exact area29383
  · exact area29385
  · exact area29388
  · exact area29392
  · exact area29395
  · exact area29418
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0344
