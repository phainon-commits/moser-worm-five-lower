import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0538
def c28455 : Cut := ⟨28455,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-16998104958570491,-16318180760227671),(-8072702332061615,-7938157293193922),(-14958332363542032,-13598483966856393),(-9956332876209325,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f28455 : AnnotatedLeaf := [⟨⟨99670568576090,[4, 0, 9, 6, 2, 7, 1, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨14849109098644314,[4, 0, 9, 6, 2, 7, 1, 11, 3, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨12140041518260503,[4, 0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨44968772852447027,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t28455 : CornerProof.Search := .done
def c28456 : Cut := ⟨28456,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,10611356628042660),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-10225422953944712),(-4079545190056918,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f28456 : AnnotatedLeaf := [⟨⟨32108581221359277,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23474914699052848,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11873112651803054,[0, 9, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4600985465712755,[4, 0, 9, 6, 2, 7, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t28456 : CornerProof.Search := .done
def c28459 : Cut := ⟨28459,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,10611356628042660),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-10225422953944712),(-4079545190056918,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f28459 : AnnotatedLeaf := [⟨⟨31864224984835003,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23570034398120209,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11996899095564117,[0, 9, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4626435559408605,[2, 7, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t28459 : CornerProof.Search := .done
def c28461 : Cut := ⟨28461,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-16998104958570491,-16318180760227671),(-8072702332061615,-7938157293193922),(-14958332363542032,-13598483966856393),(-9956332876209325,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f28461 : AnnotatedLeaf := [⟨⟨99670568576090,[4, 0, 9, 6, 2, 7, 1, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨14849109098644314,[4, 0, 9, 6, 2, 7, 1, 11, 3, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨12140041518260503,[4, 0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 1 6 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨44968772852447027,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t28461 : CornerProof.Search := .done
def c28470 : Cut := ⟨28470,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-8610882487532389),(-14958332363542032,-14278408165199213),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f28470 : AnnotatedLeaf := [⟨⟨14352496432309120,[0, 6, 2, 1, 11, 8, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨15227512044895604,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨28449795563070960,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14027789997652251,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t28470 : CornerProof.Search := .done
def c28482 : Cut := ⟨28482,[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,14148475504056880),(-18357953355256130,-17678029156913310),(-9149062643003164,-8610882487532389),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-4079545190056918,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f28482 : AnnotatedLeaf := [⟨⟨61363287264852538,[4, 0, 9, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨432949191125772,[4, 0, 9, 6, 2, 7, 10, 1, 3]⟩,(.rotate 8 .terminal)⟩,⟨⟨6900528198149865,[4, 0, 9, 6, 2, 7, 1, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3360829383799759,[4, 0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 3 7 true (.side 7 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t28482 : CornerProof.Search := .done
def c28484 : Cut := ⟨28484,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,10611356628042660),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10763603109415486,-10225422953944712),(-4079545190056918,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f28484 : AnnotatedLeaf := [⟨⟨25302678558197388,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨34725861835748508,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6174993175190773,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5854060468791264,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t28484 : CornerProof.Search := .done
def c28485 : Cut := ⟨28485,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,10611356628042660),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10763603109415486,-10225422953944712),(-4079545190056918,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f28485 : AnnotatedLeaf := [⟨⟨25302678558197388,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨34725861835748508,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6174993175190773,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5854060468791264,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t28485 : CornerProof.Search := .done
def c28486 : Cut := ⟨28486,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8610882487532389,-8476337448664696),(-13598483966856393,-12238635570170754),(-10494513031680099,-10225422953944712),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f28486 : AnnotatedLeaf := [⟨⟨25302678558197388,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨34725861835748508,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6174993175190773,[0, 9, 6, 2, 7, 1, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨5854060468791264,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩]
def t28486 : CornerProof.Search := .done
def c28487 : Cut := ⟨28487,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f28487 : AnnotatedLeaf := [⟨⟨25302678558197388,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨34725861835748508,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6174993175190773,[0, 9, 6, 2, 7, 1, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨5854060468791264,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩]
def t28487 : CornerProof.Search := .done
def c28488 : Cut := ⟨28488,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f28488 : AnnotatedLeaf := [⟨⟨25302678558197388,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨34725861835748508,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6174993175190773,[0, 9, 6, 2, 7, 1, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨5854060468791264,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩]
def t28488 : CornerProof.Search := .done
def c28490 : Cut := ⟨28490,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f28490 : AnnotatedLeaf := [⟨⟨25302678558197388,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨34725861835748508,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6174993175190773,[0, 9, 6, 2, 7, 1, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨5854060468791264,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t28490 : CornerProof.Search := .done
def c28531 : Cut := ⟨28531,[(74279496396298625,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-8610882487532389,-8072702332061615),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-5439393586742557,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f28531 : AnnotatedLeaf := [⟨⟨15874477838315814,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18422697085484808,[0, 9, 6, 2, 1, 11, 3, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13772979285096984,[6, 2, 7, 10, 1, 11, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨23987439829030329,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28531 : CornerProof.Search := .done
def c28535 : Cut := ⟨28535,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f28535 : AnnotatedLeaf := [⟨⟨14309178015156081,[0, 9, 6, 2, 7, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨808565829555529,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27376221962839862,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29563628230376462,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩]
def t28535 : CornerProof.Search := .done
def c28539 : Cut := ⟨28539,[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,10611356628042660),(-19037877553598949,-18357953355256130),(-8610882487532389,-8072702332061615),(-14278408165199213,-13598483966856393),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f28539 : AnnotatedLeaf := [⟨⟨10014823754672167,[4, 0, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨18688872865886925,[4, 0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨21106149989918919,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22247747427449923,[4, 9, 6, 2, 7, 1, 11, 8, 3]⟩,(.rotate 4 .terminal)⟩]
def t28539 : CornerProof.Search := .done
def c28541 : Cut := ⟨28541,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f28541 : AnnotatedLeaf := [⟨⟨13584285378239188,[6, 2, 10, 1, 8, 5, 4, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22965226044207077,[4, 0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨5433221493525237,[4, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30074861121956433,[4, 9, 6, 2, 7, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t28541 : CornerProof.Search := .done
def c28557 : Cut := ⟨28557,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-7534522176590841),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f28557 : AnnotatedLeaf := [⟨⟨24853666504814412,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨4568583039171344,[0, 9, 6, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨12647007032429946,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨29988337461512232,[6, 2, 10, 1, 8, 4, 0, 9]⟩,.terminal⟩]
def t28557 : CornerProof.Search := .done
def c28567 : Cut := ⟨28567,[(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-12238635570170754,-11898673470999344),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f28567 : AnnotatedLeaf := [⟨⟨16511912878514916,[0, 9, 6, 2, 1, 11, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21073253629643631,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨34076101827022797,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨396325702746590,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩]
def t28567 : CornerProof.Search := .done
def cuts : List Cut := [c28455,c28456,c28459,c28461,c28470,c28482,c28484,c28485,c28486,c28487,c28488,c28490,c28531,c28535,c28539,c28541,c28557,c28567]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28455,t28455,c28455.box),(f28456,t28456,c28456.box),(f28459,t28459,c28459.box),(f28461,t28461,c28461.box),(f28470,t28470,c28470.box),(f28482,t28482,c28482.box),(f28484,t28484,c28484.box),(f28485,t28485,c28485.box),(f28486,t28486,c28486.box),(f28487,t28487,c28487.box),(f28488,t28488,c28488.box),(f28490,t28490,c28490.box),(f28531,t28531,c28531.box),(f28535,t28535,c28535.box),(f28539,t28539,c28539.box),(f28541,t28541,c28541.box),(f28557,t28557,c28557.box),(f28567,t28567,c28567.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28455 : FifthStrict.CornerKernel.rawCheck f28455 t28455 c28455.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28455 : StrictCut c28455 := physical c28455 f28455 t28455 check28455
theorem check28456 : FifthStrict.CornerKernel.rawCheck f28456 t28456 c28456.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28456 : StrictCut c28456 := physical c28456 f28456 t28456 check28456
theorem check28459 : FifthStrict.CornerKernel.rawCheck f28459 t28459 c28459.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28459 : StrictCut c28459 := physical c28459 f28459 t28459 check28459
theorem check28461 : FifthStrict.CornerKernel.rawCheck f28461 t28461 c28461.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28461 : StrictCut c28461 := physical c28461 f28461 t28461 check28461
theorem check28470 : FifthStrict.CornerKernel.rawCheck f28470 t28470 c28470.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28470 : StrictCut c28470 := physical c28470 f28470 t28470 check28470
theorem check28482 : FifthStrict.CornerKernel.rawCheck f28482 t28482 c28482.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28482 : StrictCut c28482 := physical c28482 f28482 t28482 check28482
theorem check28484 : FifthStrict.CornerKernel.rawCheck f28484 t28484 c28484.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28484 : StrictCut c28484 := physical c28484 f28484 t28484 check28484
theorem check28485 : FifthStrict.CornerKernel.rawCheck f28485 t28485 c28485.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28485 : StrictCut c28485 := physical c28485 f28485 t28485 check28485
theorem check28486 : FifthStrict.CornerKernel.rawCheck f28486 t28486 c28486.box = true := check_of_batch batchCheckOK 8 rfl
theorem area28486 : StrictCut c28486 := physical c28486 f28486 t28486 check28486
theorem check28487 : FifthStrict.CornerKernel.rawCheck f28487 t28487 c28487.box = true := check_of_batch batchCheckOK 9 rfl
theorem area28487 : StrictCut c28487 := physical c28487 f28487 t28487 check28487
theorem check28488 : FifthStrict.CornerKernel.rawCheck f28488 t28488 c28488.box = true := check_of_batch batchCheckOK 10 rfl
theorem area28488 : StrictCut c28488 := physical c28488 f28488 t28488 check28488
theorem check28490 : FifthStrict.CornerKernel.rawCheck f28490 t28490 c28490.box = true := check_of_batch batchCheckOK 11 rfl
theorem area28490 : StrictCut c28490 := physical c28490 f28490 t28490 check28490
theorem check28531 : FifthStrict.CornerKernel.rawCheck f28531 t28531 c28531.box = true := check_of_batch batchCheckOK 12 rfl
theorem area28531 : StrictCut c28531 := physical c28531 f28531 t28531 check28531
theorem check28535 : FifthStrict.CornerKernel.rawCheck f28535 t28535 c28535.box = true := check_of_batch batchCheckOK 13 rfl
theorem area28535 : StrictCut c28535 := physical c28535 f28535 t28535 check28535
theorem check28539 : FifthStrict.CornerKernel.rawCheck f28539 t28539 c28539.box = true := check_of_batch batchCheckOK 14 rfl
theorem area28539 : StrictCut c28539 := physical c28539 f28539 t28539 check28539
theorem check28541 : FifthStrict.CornerKernel.rawCheck f28541 t28541 c28541.box = true := check_of_batch batchCheckOK 15 rfl
theorem area28541 : StrictCut c28541 := physical c28541 f28541 t28541 check28541
theorem check28557 : FifthStrict.CornerKernel.rawCheck f28557 t28557 c28557.box = true := check_of_batch batchCheckOK 16 rfl
theorem area28557 : StrictCut c28557 := physical c28557 f28557 t28557 check28557
theorem check28567 : FifthStrict.CornerKernel.rawCheck f28567 t28567 c28567.box = true := check_of_batch batchCheckOK 17 rfl
theorem area28567 : StrictCut c28567 := physical c28567 f28567 t28567 check28567
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28455
  · exact area28456
  · exact area28459
  · exact area28461
  · exact area28470
  · exact area28482
  · exact area28484
  · exact area28485
  · exact area28486
  · exact area28487
  · exact area28488
  · exact area28490
  · exact area28531
  · exact area28535
  · exact area28539
  · exact area28541
  · exact area28557
  · exact area28567
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0538
