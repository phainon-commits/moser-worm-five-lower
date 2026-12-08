import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0784B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(353711887601422013,360786125353450453),(0,7074237752028440),(-13598483966856393,-12238635570170754),(-7272791701222517,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4862820424592433),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨24958806083577600,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨47098787954350336,[2, 10, 1, 11, 4, 0]⟩,(.rotate 1 .terminal)⟩] .done
def boxR01 : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-4380140469201552),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]
def boxR01L : Box := [(61310060517579817,63668139768255964),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-4380140469201552),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨3643244759943680,[0, 2, 10, 1, 11, 12]⟩,.terminal⟩,⟨⟨68414349277984256,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR01R : Box := [(63668139768255964,66026219018932111),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-4380140469201552),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]
def boxR01RL : Box := [(63668139768255964,66026219018932111),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-4380140469201552),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,679924198342819),(-1076360310941549,0)]
def boxR01RLL : Box := [(63668139768255964,64847179393594037),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-4380140469201552),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,679924198342819),(-1076360310941549,0)]
def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨3643244759943680,[0, 2, 10, 1, 11, 12]⟩,.terminal⟩,⟨⟨68414349277984256,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR01RLR : Box := [(64847179393594037,66026219018932111),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-4380140469201552),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,679924198342819),(-1076360310941549,0)]
def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩] .done
def boxR01RR : Box := [(63668139768255964,66026219018932111),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-4380140469201552),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(679924198342819,1359848396685639),(-1076360310941549,0)]
def ruleR01RR : FullHigh.Rule := .corner [⟨⟨3643244759943680,[0, 2, 10, 1, 11, 12]⟩,.terminal⟩,⟨⟨68414349277984256,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩] .done
def boxR03 : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-2719696793371279,0),(-14781374585111583,-12916323731298583),(-8919642072225506,-5439393586742557),(-15629323131592006,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def boxR03L : Box := [(56593902016227524,57772941641565597),(360786125353450453,367860363105478894),(0,7074237752028440),(-2719696793371279,0),(-14781374585111583,-12916323731298583),(-8919642072225506,-5439393586742557),(-15629323131592006,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR03R : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-2719696793371279,0),(-14781374585111583,-12916323731298583),(-8919642072225506,-5439393586742557),(-15629323131592006,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) .done (.branch (1,0) .done (.branch (2,0) (.branch (1,1) .done .done) .done)))
def boxR04 : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-9124627912864902,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-6759949157543298),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4]⟩,(.rotate 3 .terminal)⟩] .done
def boxR05 : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-9996993175085076,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-5641792559755990),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR06 : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4468388684043862),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def boxR06L : Box := [(56593902016227524,57772941641565597),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4468388684043862),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR06R : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4468388684043862),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def boxR06RL : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(-10878787173485114,-5439393586742557),(-8610882487532389,-4468388684043862),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] .done
def boxR06RR : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4468388684043862),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def boxR06RRL : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-9687242798473938,-9149062643003164),(-10878787173485114,-5439393586742557),(-8610882487532389,-4468388684043862),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] .done
def boxR06RRR : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4468388684043862),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR07 : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-8993416798729358,-8610882487532389),(-5439393586742557,-649045087353768),(-8610882487532389,-6823926933561753),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩] .done
def boxR08 : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def boxR08L : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-9149062643003164),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR08R : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done
def boxR09 : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-4986196716528233),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def boxR09L : Box := [(56593902016227524,57772941641565597),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-4986196716528233),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR09R : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-4986196716528233),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def boxR09RL : Box := [(57772941641565597,58362461454234633),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-4986196716528233),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR09RR : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-4986196716528233),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def boxR09RRL : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(-8159090380113836,-5439393586742557),(-8610882487532389,-4986196716528233),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] .done
def boxR09RRR : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-4986196716528233),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR10 : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-5350939287181298),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR11 : Box := [(62489100142917890,63668139768255964),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-10615431078795295,-8610882487532389),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(0,339962099171409),(-2152720621883098,-1076360310941549)]
def boxR11L : Box := [(62489100142917890,63668139768255964),(343100530973379353,346637649849393573),(3537118876014220,5305678314021330),(-9518938776799475,-8159090380113836),(-10615431078795295,-8610882487532389),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(0,339962099171409),(-2152720621883098,-1076360310941549)]
def ruleR11L : FullHigh.Rule := .corner [⟨⟨20353289039877120,[10, 1, 8, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨46302023627156480,[2, 10, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨5402281370894336,[10, 1, 5, 0, 6, 2]⟩,.terminal⟩] .done
def boxR11R : Box := [(62489100142917890,63668139768255964),(343100530973379353,346637649849393573),(5305678314021330,7074237752028440),(-9518938776799475,-8159090380113836),(-10615431078795295,-8610882487532389),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(0,339962099171409),(-2152720621883098,-1076360310941549)]
def ruleR11R : FullHigh.Rule := .corner [⟨⟨61936924792150272,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10120669245777664,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done
def boxR12 : Box := [(63668139768255964,66026219018932111),(350174768725407793,353711887601422013),(7074237752028440,8842797190035550),(-12238635570170754,-11558711371827934),(-12916323731298583,-11839963420357035),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨34148514038662144,[2, 10, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨18954539999632896,[0, 2, 7, 1, 8]⟩,.terminal⟩,⟨⟨18954539999632896,[10, 1, 11, 12, 0, 6, 2]⟩,.terminal⟩] (.branch (2,0) .done .done)
def boxR13 : Box := [(63668139768255964,66026219018932111),(350174768725407793,353711887601422013),(7074237752028440,8842797190035550),(-12238635570170754,-11558711371827934),(-12916323731298583,-11839963420357035),(-8159090380113836,-5439393586742557),(-12809544464997539,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8]⟩,.terminal⟩] (.branch (1,0) .done .done)
def boxR14 : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-12078244913473535,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR15 : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-10749223295949277,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-5336803028382937),(0,1359848396685639),(-4305441243766195,-2152720621883098)]
def boxR15L : Box := [(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-10749223295949277,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-5336803028382937),(0,1359848396685639),(-4305441243766195,-2152720621883098)]
def ruleR15L : FullHigh.Rule := .corner [⟨⟨60872530234954752,[2, 10, 1, 11, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11185063802973184,[10, 1, 4, 0, 9, 2]⟩,(.rotate 2 .terminal)⟩] .done
def boxR15R : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-10749223295949277,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-5336803028382937),(0,1359848396685639),(-4305441243766195,-2152720621883098)]
def boxR15RL : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-10749223295949277,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-5336803028382937),(0,679924198342819),(-4305441243766195,-2152720621883098)]
def boxR15RLL : Box := [(63668139768255964,64847179393594037),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-10749223295949277,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-5336803028382937),(0,679924198342819),(-4305441243766195,-2152720621883098)]
def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨60872530234954752,[2, 10, 1, 11, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11185063802973184,[10, 1, 4, 0, 9, 2]⟩,(.rotate 2 .terminal)⟩] .done
def boxR15RLR : Box := [(64847179393594037,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-10749223295949277,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-5336803028382937),(0,679924198342819),(-4305441243766195,-2152720621883098)]
def boxR15RLRL : Box := [(64847179393594037,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-10749223295949277,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-6973842757957663),(0,679924198342819),(-4305441243766195,-2152720621883098)]
def ruleR15RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR15RLRR : Box := [(64847179393594037,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-10749223295949277,-8610882487532389),(-8159090380113836,-5439393586742557),(-6973842757957663,-5336803028382937),(0,679924198342819),(-4305441243766195,-2152720621883098)]
def ruleR15RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done
def boxR15RR : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-10749223295949277,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-5336803028382937),(679924198342819,1359848396685639),(-4305441243766195,-2152720621883098)]
def ruleR15RR : FullHigh.Rule := .corner [⟨⟨60872530234954752,[2, 10, 1, 11, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11185063802973184,[10, 1, 4, 0, 9, 2]⟩,(.rotate 2 .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01L,boxR01L),(ruleR01RLL,boxR01RLL),(ruleR01RLR,boxR01RLR),(ruleR01RR,boxR01RR),(ruleR02,boxR02),(ruleR03L,boxR03L),(ruleR03R,boxR03R),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06L,boxR06L),(ruleR06RL,boxR06RL),(ruleR06RRL,boxR06RRL),(ruleR06RRR,boxR06RRR),(ruleR07,boxR07),(ruleR08L,boxR08L),(ruleR08R,boxR08R),(ruleR09L,boxR09L),(ruleR09RL,boxR09RL),(ruleR09RRL,boxR09RRL),(ruleR09RRR,boxR09RRR),(ruleR10,boxR10),(ruleR11L,boxR11L),(ruleR11R,boxR11R),(ruleR12,boxR12),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15L,boxR15L),(ruleR15RLL,boxR15RLL),(ruleR15RLRL,boxR15RLRL),(ruleR15RLRR,boxR15RLRR),(ruleR15RR,boxR15RR)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((784,348,2,0),boxR00),((784,398,6,0),boxR01),((784,398,8,0),boxR02),((784,413,13,0),boxR03),((784,428,4,0),boxR04),((784,428,7,0),boxR05),((784,428,8,0),boxR06),((784,428,11,0),boxR07),((784,885,0,0),boxR08),((784,885,1,0),boxR09),((784,885,5,0),boxR10),((784,983,0,0),boxR11),((784,1619,1,0),boxR12),((784,1619,2,0),boxR13),((784,1637,3,0),boxR14),((784,1637,7,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 784 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 784 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (784,348,2,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit
theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit
theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 0 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right
theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (784,398,6,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (784,398,8,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : stationaryView.lookup (784,413,13,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (784,428,4,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (784,428,7,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit
theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit
theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit
theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit
theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 4 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right
theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 4 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : stationaryView.lookup (784,428,8,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (784,428,11,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit
theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right
theorem source_R08 : stationaryView.lookup (784,885,0,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit
theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit
theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit
theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit
theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 4 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right
theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 0 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 0 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right
theorem source_R09 : stationaryView.lookup (784,885,1,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (784,885,5,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit
theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right
theorem source_R11 : stationaryView.lookup (784,983,0,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (784,1619,1,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (784,1619,2,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (784,1637,3,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := CloudMiddle.rule_of_checkRules batchRulesOK 27 rfl
theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit
theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 28 rfl
theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit
theorem geometryR15RLRL : EfficientHigh.check ruleR15RLRL boxR15RLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 29 rfl
theorem areaR15RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRL boxR15RLRL).symm.trans geometryR15RLRL) hit
theorem geometryR15RLRR : EfficientHigh.check ruleR15RLRR boxR15RLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 30 rfl
theorem areaR15RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRR boxR15RLRR).symm.trans geometryR15RLRR) hit
theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLR 6 hit with left | right
  · exact areaR15RLRL p w left
  · exact areaR15RLRR p w right
theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 0 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right
theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 31 rfl
theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit
theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 0 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right
theorem source_R15 : stationaryView.lookup (784,1637,7,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0784B000
