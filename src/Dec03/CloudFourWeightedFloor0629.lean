import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0629
def c11140 : Cut := ⟨11140,[(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f11140 : AnnotatedLeaf := [⟨⟨10535734936908046,[9, 5, 1, 11, 6, 4, 7, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨4975839945618916,[9, 8, 10, 1, 6, 4, 7, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨24499890138725308,[9, 8, 5, 3, 10, 1, 6, 4, 7, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨22375796127580129,[9, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨9670332889095535,[9, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 7 .terminal)⟩]
def t11140 : CornerProof.Search := .done
def c11141 : Cut := ⟨11141,[(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f11141 : AnnotatedLeaf := [⟨⟨11518972851709512,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨625092566634809,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3890791727597648,[0, 8, 5, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 8 true) (.cut 1 6 true (.side 5 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨12963026275607196,[0, 9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨43059710616378768,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t11141 : CornerProof.Search := .done
def c11146 : Cut := ⟨11146,[(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f11146 : AnnotatedLeaf := [⟨⟨11518972851709512,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨625092566634809,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3890791727597648,[0, 8, 5, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 8 true) (.cut 1 6 true (.side 5 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨12963026275607196,[0, 9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨43059710616378768,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t11146 : CornerProof.Search := .done
def c11149 : Cut := ⟨11149,[(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f11149 : AnnotatedLeaf := [⟨⟨11518972851709512,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨625092566634809,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3890791727597648,[0, 8, 5, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 8 true) (.cut 0 2 true (.side 8 true) .terminal (.cut 2 4 true (.side 1 true) .terminal .terminal)) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨12963026275607196,[0, 9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨43059710616378768,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t11149 : CornerProof.Search := .done
def c11150 : Cut := ⟨11150,[(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f11150 : AnnotatedLeaf := [⟨⟨11518972851709512,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨625092566634809,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3890791727597648,[0, 8, 5, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 8 true) (.cut 1 6 true (.side 5 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨12963026275607196,[0, 9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨43059710616378768,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t11150 : CornerProof.Search := .done
def c11151 : Cut := ⟨11151,[(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f11151 : AnnotatedLeaf := [⟨⟨11518972851709512,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨625092566634809,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3890791727597648,[0, 8, 5, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 8 true) (.cut 1 6 true (.side 5 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨12963026275607196,[0, 9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨43059710616378768,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t11151 : CornerProof.Search := .done
def c11180 : Cut := ⟨11180,[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8257886745859387,-4305441243766195)]⟩
def f11180 : AnnotatedLeaf := [⟨⟨946578097949198,[4, 0, 9, 1, 6]⟩,.terminal⟩,⟨⟨27140078724310136,[9, 8, 5, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2013617974207683,[2, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22697726903392726,[2, 1, 6, 4, 7, 0, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19259592338068190,[9, 8, 5, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t11180 : CornerProof.Search := .done
def c11187 : Cut := ⟨11187,[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]⟩
def f11187 : AnnotatedLeaf := [⟨⟨946578097949198,[4, 0, 9, 1, 6]⟩,.terminal⟩,⟨⟨27140078724310136,[9, 8, 5, 1, 11, 6, 4, 7, 0]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2013617974207683,[2, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22697726903392726,[2, 1, 6, 4, 7, 0, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19259592338068190,[9, 8, 5, 10, 1, 6, 4, 7, 0]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t11187 : CornerProof.Search := .done
def c11201 : Cut := ⟨11201,[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f11201 : AnnotatedLeaf := [⟨⟨2077395288013143,[0, 2, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨20821431845015804,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21011159850405638,[0, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6800898839716706,[0, 9, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21346708214776642,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11201 : CornerProof.Search := .done
def c11226 : Cut := ⟨11226,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,0),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f11226 : AnnotatedLeaf := [⟨⟨2706159405236966,[2, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨33301984033778286,[2, 7, 10, 1, 11, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18129737857666763,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12565487988064462,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨5354224753181457,[2, 7, 10, 1, 11, 8, 5, 0, 9]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t11226 : CornerProof.Search := .done
def c11242 : Cut := ⟨11242,[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(14148475504056880,17685594380071100),(-21757574346970227,-16731892230637029),(8072702332061613,8610882487532388),(-21344752787847236,-16318180760227671),(9603116278010596,12544422959253791),(-8159090380113836,-5439393586742557),(-1865210821671765,0)]⟩
def f11242 : AnnotatedLeaf := [⟨⟨13963940556208777,[4, 0, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨612064913920721,[4, 0, 2, 7, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨34398398621658936,[9, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨13734306839067956,[2, 10, 1, 11, 8, 5, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9348883107071543,[5, 9, 7, 10, 1, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t11242 : CornerProof.Search := .done
def c11243 : Cut := ⟨11243,[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(6458161865649291,6996342021120065),(-21757574346970227,-16318180760227671),(8610882487532388,11396512339736341),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]⟩
def f11243 : AnnotatedLeaf := [⟨⟨13963940556208777,[4, 0, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨612064913920721,[4, 0, 2, 7, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨34398398621658936,[9, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨13734306839067956,[2, 10, 1, 11, 8, 5, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9348883107071543,[5, 9, 7, 10, 1, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t11243 : CornerProof.Search := .done
def c11244 : Cut := ⟨11244,[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(6996342021120065,7534522176590839),(-21757574346970227,-16318180760227671),(8661946101547365,11900496843380477),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]⟩
def f11244 : AnnotatedLeaf := [⟨⟨13963940556208777,[4, 0, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨612064913920721,[4, 0, 2, 7, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨34398398621658936,[9, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨13734306839067956,[2, 10, 1, 11, 8, 5, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9348883107071543,[5, 9, 7, 10, 1, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t11244 : CornerProof.Search := .done
def c11245 : Cut := ⟨11245,[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(7534522176590839,8072702332061613),(-21757574346970227,-16318180760227671),(9105867718257126,12404458288594520),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]⟩
def f11245 : AnnotatedLeaf := [⟨⟨13963940556208777,[4, 0, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨612064913920721,[4, 0, 2, 7, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨34398398621658936,[9, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨13734306839067956,[2, 10, 1, 11, 8, 5, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9348883107071543,[5, 9, 7, 10, 1, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t11245 : CornerProof.Search := .done
def c11291 : Cut := ⟨11291,[(60720540704910780,61310060517579817),(325414936593308252,328952055469322472),(2652839157010665,3537118876014220),(0,1359848396685639),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2039772595028460,-1359848396685640),(-2152720621883098,0)]⟩
def f11291 : AnnotatedLeaf := [⟨⟨3988042750169506,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19743332804073453,[0, 2, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8162506710867273,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19844650537193304,[0, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20319061235624397,[0, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t11291 : CornerProof.Search := .done
def c11292 : Cut := ⟨11292,[(60720540704910780,61310060517579817),(325414936593308252,328952055469322472),(2652839157010665,3537118876014220),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2039772595028460,-1359848396685640),(-2152720621883098,0)]⟩
def f11292 : AnnotatedLeaf := [⟨⟨3988042750169506,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19743332804073453,[0, 2, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8162506710867273,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19844650537193304,[0, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20319061235624397,[0, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t11292 : CornerProof.Search := .done
def c11405 : Cut := ⟨11405,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]⟩
def f11405 : AnnotatedLeaf := [⟨⟨13432731743355659,[2, 7, 1, 8, 4, 10, 11, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9788751546385513,[0, 2, 1, 9, 8, 4, 10, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨21079518851177269,[2, 7, 1, 4, 10, 11, 0, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12409492219704516,[10, 0, 6, 2, 12, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15347099677304977,[10, 0, 6, 2, 7, 1, 9, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t11405 : CornerProof.Search := .done
def c11411 : Cut := ⟨11411,[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-8610882487532389,-4340243620534632),(0,2719696793371278),(-2152720621883098,0)]⟩
def f11411 : AnnotatedLeaf := [⟨⟨3287906014408636,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨29568845386793962,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4673434116313527,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17177292901522012,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17350115618889796,[0, 9, 2, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t11411 : CornerProof.Search := .done
def cuts : List Cut := [c11140,c11141,c11146,c11149,c11150,c11151,c11180,c11187,c11201,c11226,c11242,c11243,c11244,c11245,c11291,c11292,c11405,c11411]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11140,t11140,c11140.box),(f11141,t11141,c11141.box),(f11146,t11146,c11146.box),(f11149,t11149,c11149.box),(f11150,t11150,c11150.box),(f11151,t11151,c11151.box),(f11180,t11180,c11180.box),(f11187,t11187,c11187.box),(f11201,t11201,c11201.box),(f11226,t11226,c11226.box),(f11242,t11242,c11242.box),(f11243,t11243,c11243.box),(f11244,t11244,c11244.box),(f11245,t11245,c11245.box),(f11291,t11291,c11291.box),(f11292,t11292,c11292.box),(f11405,t11405,c11405.box),(f11411,t11411,c11411.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11140 : FifthStrict.CornerKernel.rawCheck f11140 t11140 c11140.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11140 : StrictCut c11140 := physical c11140 f11140 t11140 check11140
theorem check11141 : FifthStrict.CornerKernel.rawCheck f11141 t11141 c11141.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11141 : StrictCut c11141 := physical c11141 f11141 t11141 check11141
theorem check11146 : FifthStrict.CornerKernel.rawCheck f11146 t11146 c11146.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11146 : StrictCut c11146 := physical c11146 f11146 t11146 check11146
theorem check11149 : FifthStrict.CornerKernel.rawCheck f11149 t11149 c11149.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11149 : StrictCut c11149 := physical c11149 f11149 t11149 check11149
theorem check11150 : FifthStrict.CornerKernel.rawCheck f11150 t11150 c11150.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11150 : StrictCut c11150 := physical c11150 f11150 t11150 check11150
theorem check11151 : FifthStrict.CornerKernel.rawCheck f11151 t11151 c11151.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11151 : StrictCut c11151 := physical c11151 f11151 t11151 check11151
theorem check11180 : FifthStrict.CornerKernel.rawCheck f11180 t11180 c11180.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11180 : StrictCut c11180 := physical c11180 f11180 t11180 check11180
theorem check11187 : FifthStrict.CornerKernel.rawCheck f11187 t11187 c11187.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11187 : StrictCut c11187 := physical c11187 f11187 t11187 check11187
theorem check11201 : FifthStrict.CornerKernel.rawCheck f11201 t11201 c11201.box = true := check_of_batch batchCheckOK 8 rfl
theorem area11201 : StrictCut c11201 := physical c11201 f11201 t11201 check11201
theorem check11226 : FifthStrict.CornerKernel.rawCheck f11226 t11226 c11226.box = true := check_of_batch batchCheckOK 9 rfl
theorem area11226 : StrictCut c11226 := physical c11226 f11226 t11226 check11226
theorem check11242 : FifthStrict.CornerKernel.rawCheck f11242 t11242 c11242.box = true := check_of_batch batchCheckOK 10 rfl
theorem area11242 : StrictCut c11242 := physical c11242 f11242 t11242 check11242
theorem check11243 : FifthStrict.CornerKernel.rawCheck f11243 t11243 c11243.box = true := check_of_batch batchCheckOK 11 rfl
theorem area11243 : StrictCut c11243 := physical c11243 f11243 t11243 check11243
theorem check11244 : FifthStrict.CornerKernel.rawCheck f11244 t11244 c11244.box = true := check_of_batch batchCheckOK 12 rfl
theorem area11244 : StrictCut c11244 := physical c11244 f11244 t11244 check11244
theorem check11245 : FifthStrict.CornerKernel.rawCheck f11245 t11245 c11245.box = true := check_of_batch batchCheckOK 13 rfl
theorem area11245 : StrictCut c11245 := physical c11245 f11245 t11245 check11245
theorem check11291 : FifthStrict.CornerKernel.rawCheck f11291 t11291 c11291.box = true := check_of_batch batchCheckOK 14 rfl
theorem area11291 : StrictCut c11291 := physical c11291 f11291 t11291 check11291
theorem check11292 : FifthStrict.CornerKernel.rawCheck f11292 t11292 c11292.box = true := check_of_batch batchCheckOK 15 rfl
theorem area11292 : StrictCut c11292 := physical c11292 f11292 t11292 check11292
theorem check11405 : FifthStrict.CornerKernel.rawCheck f11405 t11405 c11405.box = true := check_of_batch batchCheckOK 16 rfl
theorem area11405 : StrictCut c11405 := physical c11405 f11405 t11405 check11405
theorem check11411 : FifthStrict.CornerKernel.rawCheck f11411 t11411 c11411.box = true := check_of_batch batchCheckOK 17 rfl
theorem area11411 : StrictCut c11411 := physical c11411 f11411 t11411 check11411
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11140
  · exact area11141
  · exact area11146
  · exact area11149
  · exact area11150
  · exact area11151
  · exact area11180
  · exact area11187
  · exact area11201
  · exact area11226
  · exact area11242
  · exact area11243
  · exact area11244
  · exact area11245
  · exact area11291
  · exact area11292
  · exact area11405
  · exact area11411
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0629
