import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0490
def c17123 : Cut := ⟨17123,[(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(9149062643003162,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]⟩
def f17123 : AnnotatedLeaf := [⟨⟨25051080893760272,[4, 7, 0, 2, 8, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨11300461800669198,[9, 2, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨10871775249009282,[4, 7, 12, 9, 2, 8, 10, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨24834276094489182,[9, 8, 5, 1, 11, 6, 4, 7, 12]⟩,.terminal⟩]
def t17123 : CornerProof.Search := .done
def c17124 : Cut := ⟨17124,[(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(9149062643003162,9687242798473936),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]⟩
def f17124 : AnnotatedLeaf := [⟨⟨25051080893760272,[4, 7, 0, 2, 8, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨11300461800669198,[9, 2, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10871775249009282,[4, 7, 12, 9, 2, 8, 10, 1, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨24834276094489182,[9, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t17124 : CornerProof.Search := .done
def c17139 : Cut := ⟨17139,[(1179039625338073,1768559438007109),(125567720098504814,127336279536511924),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(9418152720738549,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]⟩
def f17139 : AnnotatedLeaf := [⟨⟨25051080893760272,[4, 7, 0, 2, 8, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨11300461800669198,[9, 2, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨10871775249009282,[4, 7, 12, 9, 2, 8, 10, 1, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨24834276094489182,[9, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t17139 : CornerProof.Search := .done
def c17141 : Cut := ⟨17141,[(1768559438007109,2358079250676146),(125567720098504814,127336279536511924),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(9149062643003162,9418152720738549),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]⟩
def f17141 : AnnotatedLeaf := [⟨⟨25051080893760272,[4, 7, 0, 2, 8, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨11300461800669198,[9, 2, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨10871775249009282,[4, 7, 12, 9, 2, 8, 10, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨24834276094489182,[9, 8, 5, 1, 11, 6, 4, 7, 12]⟩,.terminal⟩]
def t17141 : CornerProof.Search := .done
def c17142 : Cut := ⟨17142,[(1768559438007109,2358079250676146),(125567720098504814,127336279536511924),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(9418152720738549,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]⟩
def f17142 : AnnotatedLeaf := [⟨⟨25051080893760272,[4, 7, 0, 2, 8, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨11300461800669198,[9, 2, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨10871775249009282,[4, 7, 12, 9, 2, 8, 10, 1, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨24834276094489182,[9, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t17142 : CornerProof.Search := .done
def c17144 : Cut := ⟨17144,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-13598483966856393,-12238635570170754),(7534522176590839,8072702332061613),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f17144 : AnnotatedLeaf := [⟨⟨9425499929199439,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21828091277590029,[9, 2, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15424529756786285,[9, 2, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨25379473074352182,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩]
def t17144 : CornerProof.Search := .done
def c17149 : Cut := ⟨17149,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(7534522176590839,8072702332061613),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f17149 : AnnotatedLeaf := [⟨⟨9425499929199439,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21828091277590029,[9, 2, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15424529756786285,[9, 2, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨25379473074352182,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩]
def t17149 : CornerProof.Search := .done
def c17151 : Cut := ⟨17151,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(7534522176590839,8072702332061613),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f17151 : AnnotatedLeaf := [⟨⟨9425499929199439,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21828091277590029,[9, 2, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15424529756786285,[9, 2, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨25379473074352182,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩]
def t17151 : CornerProof.Search := .done
def c17198 : Cut := ⟨17198,[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-7534522176590841,-6996342021120067),(-19037877553598949,-16318180760227671),(-12247778417846270,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f17198 : AnnotatedLeaf := [⟨⟨23386350390931844,[4, 9, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8818615532763095,[8, 5, 10, 1, 4, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨8443093505954405,[4, 0, 8, 10, 1, 11, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31409534608278590,[8, 5, 10, 1, 6, 4, 0]⟩,(.rotate 6 .terminal)⟩]
def t17198 : CornerProof.Search := .done
def c17199 : Cut := ⟨17199,[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6996342021120067,-6458161865649292),(-19037877553598949,-16318180760227671),(-11838942364249517,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f17199 : AnnotatedLeaf := [⟨⟨23386350390931844,[4, 9, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8818615532763095,[8, 5, 10, 1, 4, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨8443093505954405,[4, 0, 8, 10, 1, 11, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31409534608278590,[8, 5, 10, 1, 6, 4, 0]⟩,(.rotate 6 .terminal)⟩]
def t17199 : CornerProof.Search := .done
def c17218 : Cut := ⟨17218,[(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f17218 : AnnotatedLeaf := [⟨⟨20933175735430873,[4, 12, 9, 2, 3, 1, 6]⟩,.terminal⟩,⟨⟨10510438624653608,[0, 2, 5, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨39923651714001445,[4, 7, 0, 9, 8, 5, 1, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨690327963842008,[4, 12, 9, 8, 5, 10, 1, 6]⟩,.terminal⟩]
def t17218 : CornerProof.Search := .done
def c17237 : Cut := ⟨17237,[(4716158501352293,7074237752028440),(127336279536511924,129104838974519034),(3537118876014220,14148475504056880),(-8159090380113836,-6799241983428197),(6996342021120065,7534522176590839),(-5439393586742557,-2719696793371279),(8610882487532388,9149062643003162),(-5439393586742557,0),(0,4305441243766194)]⟩
def f17237 : AnnotatedLeaf := [⟨⟨387183106876326,[0, 2, 8, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨1001876681827551,[4, 7, 0, 2, 8, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨20830477450968167,[4, 7, 0, 2, 8, 3, 1, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨49838056798255890,[0, 2, 8, 5, 1, 6, 4, 7]⟩,(.rotate 5 .terminal)⟩]
def t17237 : CornerProof.Search := .done
def c17244 : Cut := ⟨17244,[(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f17244 : AnnotatedLeaf := [⟨⟨25848904690467342,[0, 2, 3, 1, 4, 12]⟩,.terminal⟩,⟨⟨29815710626500754,[9, 8, 10, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨66873410501742,[12, 0, 2, 1, 4]⟩,.terminal⟩,⟨⟨16326105310458096,[9, 2, 10, 1, 6, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t17244 : CornerProof.Search := .done
def c17247 : Cut := ⟨17247,[(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(0,2152720621883097),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]⟩
def f17247 : AnnotatedLeaf := [⟨⟨7112873706313390,[0, 9, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15514490996811659,[0, 9, 8, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨25670373256420593,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23759856078382293,[0, 9, 8, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t17247 : CornerProof.Search := .done
def c17251 : Cut := ⟨17251,[(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f17251 : AnnotatedLeaf := [⟨⟨7112873706313390,[0, 9, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15514490996811659,[0, 9, 8, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨25670373256420593,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23759856078382293,[0, 9, 8, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t17251 : CornerProof.Search := .done
def c17280 : Cut := ⟨17280,[(16506554754733027,18864634005409174),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]⟩
def f17280 : AnnotatedLeaf := [⟨⟨14884126783538755,[0, 2, 1, 11, 6, 7]⟩,.terminal⟩,⟨⟨6785901139167523,[0, 2, 3, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨11102562835505995,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨39285003279715660,[0, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t17280 : CornerProof.Search := .done
def c17285 : Cut := ⟨17285,[(16506554754733027,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]⟩
def f17285 : AnnotatedLeaf := [⟨⟨14884126783538755,[0, 2, 1, 11, 6, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨6785901139167523,[0, 2, 3, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨11102562835505995,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨39285003279715660,[0, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t17285 : CornerProof.Search := .done
def c17300 : Cut := ⟨17300,[(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,4305441243766194)]⟩
def f17300 : AnnotatedLeaf := [⟨⟨11252504733648383,[0, 9, 2, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3794311076751693,[0, 9, 8, 5, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨31568378120993482,[0, 9, 8, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25442400106534376,[0, 9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t17300 : CornerProof.Search := .done
def cuts : List Cut := [c17123,c17124,c17139,c17141,c17142,c17144,c17149,c17151,c17198,c17199,c17218,c17237,c17244,c17247,c17251,c17280,c17285,c17300]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17123,t17123,c17123.box),(f17124,t17124,c17124.box),(f17139,t17139,c17139.box),(f17141,t17141,c17141.box),(f17142,t17142,c17142.box),(f17144,t17144,c17144.box),(f17149,t17149,c17149.box),(f17151,t17151,c17151.box),(f17198,t17198,c17198.box),(f17199,t17199,c17199.box),(f17218,t17218,c17218.box),(f17237,t17237,c17237.box),(f17244,t17244,c17244.box),(f17247,t17247,c17247.box),(f17251,t17251,c17251.box),(f17280,t17280,c17280.box),(f17285,t17285,c17285.box),(f17300,t17300,c17300.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17123 : FifthStrict.CornerKernel.rawCheck f17123 t17123 c17123.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17123 : StrictCut c17123 := physical c17123 f17123 t17123 check17123
theorem check17124 : FifthStrict.CornerKernel.rawCheck f17124 t17124 c17124.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17124 : StrictCut c17124 := physical c17124 f17124 t17124 check17124
theorem check17139 : FifthStrict.CornerKernel.rawCheck f17139 t17139 c17139.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17139 : StrictCut c17139 := physical c17139 f17139 t17139 check17139
theorem check17141 : FifthStrict.CornerKernel.rawCheck f17141 t17141 c17141.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17141 : StrictCut c17141 := physical c17141 f17141 t17141 check17141
theorem check17142 : FifthStrict.CornerKernel.rawCheck f17142 t17142 c17142.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17142 : StrictCut c17142 := physical c17142 f17142 t17142 check17142
theorem check17144 : FifthStrict.CornerKernel.rawCheck f17144 t17144 c17144.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17144 : StrictCut c17144 := physical c17144 f17144 t17144 check17144
theorem check17149 : FifthStrict.CornerKernel.rawCheck f17149 t17149 c17149.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17149 : StrictCut c17149 := physical c17149 f17149 t17149 check17149
theorem check17151 : FifthStrict.CornerKernel.rawCheck f17151 t17151 c17151.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17151 : StrictCut c17151 := physical c17151 f17151 t17151 check17151
theorem check17198 : FifthStrict.CornerKernel.rawCheck f17198 t17198 c17198.box = true := check_of_batch batchCheckOK 8 rfl
theorem area17198 : StrictCut c17198 := physical c17198 f17198 t17198 check17198
theorem check17199 : FifthStrict.CornerKernel.rawCheck f17199 t17199 c17199.box = true := check_of_batch batchCheckOK 9 rfl
theorem area17199 : StrictCut c17199 := physical c17199 f17199 t17199 check17199
theorem check17218 : FifthStrict.CornerKernel.rawCheck f17218 t17218 c17218.box = true := check_of_batch batchCheckOK 10 rfl
theorem area17218 : StrictCut c17218 := physical c17218 f17218 t17218 check17218
theorem check17237 : FifthStrict.CornerKernel.rawCheck f17237 t17237 c17237.box = true := check_of_batch batchCheckOK 11 rfl
theorem area17237 : StrictCut c17237 := physical c17237 f17237 t17237 check17237
theorem check17244 : FifthStrict.CornerKernel.rawCheck f17244 t17244 c17244.box = true := check_of_batch batchCheckOK 12 rfl
theorem area17244 : StrictCut c17244 := physical c17244 f17244 t17244 check17244
theorem check17247 : FifthStrict.CornerKernel.rawCheck f17247 t17247 c17247.box = true := check_of_batch batchCheckOK 13 rfl
theorem area17247 : StrictCut c17247 := physical c17247 f17247 t17247 check17247
theorem check17251 : FifthStrict.CornerKernel.rawCheck f17251 t17251 c17251.box = true := check_of_batch batchCheckOK 14 rfl
theorem area17251 : StrictCut c17251 := physical c17251 f17251 t17251 check17251
theorem check17280 : FifthStrict.CornerKernel.rawCheck f17280 t17280 c17280.box = true := check_of_batch batchCheckOK 15 rfl
theorem area17280 : StrictCut c17280 := physical c17280 f17280 t17280 check17280
theorem check17285 : FifthStrict.CornerKernel.rawCheck f17285 t17285 c17285.box = true := check_of_batch batchCheckOK 16 rfl
theorem area17285 : StrictCut c17285 := physical c17285 f17285 t17285 check17285
theorem check17300 : FifthStrict.CornerKernel.rawCheck f17300 t17300 c17300.box = true := check_of_batch batchCheckOK 17 rfl
theorem area17300 : StrictCut c17300 := physical c17300 f17300 t17300 check17300
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17123
  · exact area17124
  · exact area17139
  · exact area17141
  · exact area17142
  · exact area17144
  · exact area17149
  · exact area17151
  · exact area17198
  · exact area17199
  · exact area17218
  · exact area17237
  · exact area17244
  · exact area17247
  · exact area17251
  · exact area17280
  · exact area17285
  · exact area17300
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0490
