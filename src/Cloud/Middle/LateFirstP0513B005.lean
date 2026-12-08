import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0513B005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-8610882487532389,-5848576237366632),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-8072702332061615,-7534522176590841),(-10878787173485114,-8159090380113836),(-8610882487532389,-6344617111844026),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-6940738778680699,-6458161865649292),(-4079545190056918,-2719696793371279),(-6458161865649292,-5082332355613935),(-1699810495857050,-1359848396685640),(-2152720621883098,-1076360310941549)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,.terminal⟩] .done
def boxR03 : Box := [(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(-2719696793371279,0),(-5919981710178518,-5381801554707744),(-8159090380113836,-5439393586742557),(-8610882487532389,-6088481188076807),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR04 : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3132300378272305,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨3737944087646720,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨68319649950281216,[1, 4, 12, 0, 2, 10]⟩,.terminal⟩] (.branch (2,3) .done .done)
def boxR05 : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,2652839157010665),(-4759469388399738,-4079545190056918),(-2642693526366558,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2568211914865193),(-2719696793371279,-2039772595028460),(-538180155470775,0)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done
def boxR06 : Box := [(59541501079572706,60131020892241743),(330720614907329582,332489174345336692),(3094979016512442,3537118876014220),(-4079545190056918,-3399620991714099),(-4239556823809496,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3707690354728324),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR07 : Box := [(58951981266903670,60131020892241743),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-4079545190056918,-3399620991714099),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]
def boxR07L : Box := [(58951981266903670,59541501079572706),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-4079545190056918,-3399620991714099),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]
def ruleR07L : FullHigh.Rule := .corner [⟨⟨23894262068462848,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨48163331969465088,[0, 2, 1, 4, 12]⟩,.terminal⟩] .done
def boxR07R : Box := [(59541501079572706,60131020892241743),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-4079545190056918,-3399620991714099),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]
def boxR07RL : Box := [(59541501079572706,60131020892241743),(334257733783343802,336026293221350912),(2652839157010665,3094979016512442),(-4079545190056918,-3399620991714099),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]
def ruleR07RL : FullHigh.Rule := .corner [⟨⟨23894262068462848,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨48163331969465088,[0, 2, 1, 4, 12]⟩,.terminal⟩] .done
def boxR07RR : Box := [(59541501079572706,60131020892241743),(334257733783343802,336026293221350912),(3094979016512442,3537118876014220),(-4079545190056918,-3399620991714099),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]
def boxR07RRL : Box := [(59541501079572706,59836260985907224),(334257733783343802,336026293221350912),(3094979016512442,3537118876014220),(-4079545190056918,-3399620991714099),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]
def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨23894262068462848,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨48163331969465088,[0, 2, 1, 4, 12]⟩,.terminal⟩] .done
def boxR07RRR : Box := [(59836260985907224,60131020892241743),(334257733783343802,336026293221350912),(3094979016512442,3537118876014220),(-4079545190056918,-3399620991714099),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]
def boxR07RRRL : Box := [(59836260985907224,60131020892241743),(334257733783343802,336026293221350912),(3094979016512442,3537118876014220),(-4079545190056918,-3399620991714099),(-3229080932824647,-2152720621883098),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]
def ruleR07RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR07RRRR : Box := [(59836260985907224,60131020892241743),(334257733783343802,336026293221350912),(3094979016512442,3537118876014220),(-4079545190056918,-3399620991714099),(-3229080932824647,-2152720621883098),(-7479166181771017,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]
def ruleR07RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) .done (.branch (0,1) .done .done)))
def boxR08 : Box := [(58951981266903670,60131020892241743),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-4079545190056918,-3399620991714099),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]
def boxR08L : Box := [(58951981266903670,59541501079572706),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-4079545190056918,-3399620991714099),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]
def ruleR08L : FullHigh.Rule := .corner [⟨⟨23894262068462848,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨48163331969465088,[0, 2, 1, 4, 12]⟩,.terminal⟩] .done
def boxR08R : Box := [(59541501079572706,60131020892241743),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-4079545190056918,-3399620991714099),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]
def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,1) .done (.branch (1,0) .done .done))) .done)
def boxR09 : Box := [(60720540704910780,61310060517579817),(334257733783343802,336026293221350912),(3316048946263331,3537118876014220),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1699810495857050),(-807270233206162,-538180155470775)]
def boxR09L : Box := [(60720540704910780,61015300611245298),(334257733783343802,336026293221350912),(3316048946263331,3537118876014220),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1699810495857050),(-807270233206162,-538180155470775)]
def ruleR09L : FullHigh.Rule := .corner [⟨⟨40952693790233856,[2, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨31104900247694080,[12, 0, 9, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩] (.branch (1,1) (.branch (2,1) .done .done) .done)
def boxR09R : Box := [(61015300611245298,61310060517579817),(334257733783343802,336026293221350912),(3316048946263331,3537118876014220),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1699810495857050),(-807270233206162,-538180155470775)]
def boxR09RL : Box := [(61015300611245298,61310060517579817),(334257733783343802,336026293221350912),(3316048946263331,3537118876014220),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1699810495857050),(-807270233206162,-672725194338469)]
def ruleR09RL : FullHigh.Rule := .corner [⟨⟨40788312216704000,[2, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨31269281821223936,[12, 0, 9, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩] .done
def boxR09RR : Box := [(61015300611245298,61310060517579817),(334257733783343802,336026293221350912),(3316048946263331,3537118876014220),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1699810495857050),(-672725194338469,-538180155470775)]
def boxR09RRL : Box := [(61015300611245298,61310060517579817),(334257733783343802,336026293221350912),(3316048946263331,3537118876014220),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1869791545442755),(-672725194338469,-538180155470775)]
def boxR09RRLL : Box := [(61015300611245298,61310060517579817),(334257733783343802,336026293221350912),(3316048946263331,3537118876014220),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1869791545442755),(-672725194338469,-538180155470775)]
def ruleR09RRLL : FullHigh.Rule := .corner [⟨⟨43565386714614272,[0, 2, 7, 10, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨28492207323313664,[4, 12, 0, 9, 2, 7, 10, 1]⟩,.terminal⟩] .done
def boxR09RRLR : Box := [(61015300611245298,61310060517579817),(334257733783343802,336026293221350912),(3316048946263331,3537118876014220),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-3767261088295421,-3229080932824647),(-2039772595028460,-1869791545442755),(-672725194338469,-538180155470775)]
def ruleR09RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done
def boxR09RRR : Box := [(61015300611245298,61310060517579817),(334257733783343802,336026293221350912),(3316048946263331,3537118876014220),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-1869791545442755,-1699810495857050),(-672725194338469,-538180155470775)]
def boxR09RRRL : Box := [(61015300611245298,61310060517579817),(334257733783343802,336026293221350912),(3316048946263331,3537118876014220),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1869791545442755,-1699810495857050),(-672725194338469,-538180155470775)]
def ruleR09RRRL : FullHigh.Rule := .corner [⟨⟨43789308575001344,[0, 2, 7, 10, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨28268285462926592,[0, 2, 7, 10, 1, 4, 12]⟩,.terminal⟩] .done
def boxR09RRRR : Box := [(61015300611245298,61310060517579817),(334257733783343802,336026293221350912),(3316048946263331,3537118876014220),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-3767261088295421,-3229080932824647),(-1869791545442755,-1699810495857050),(-672725194338469,-538180155470775)]
def ruleR09RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done
def boxR10 : Box := [(59541501079572706,60131020892241743),(325414936593308252,327183496031315362),(3094979016512442,3537118876014220),(-2039772595028460,-1359848396685640),(-3229080932824647,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-3434647557671986),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done
def boxR11 : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]
def boxR11L : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,-807270233206162)]
def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 12, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done
def boxR11R : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-807270233206162,-538180155470775)]
def boxR11RL : Box := [(60131020892241743,60720540704910780),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-807270233206162,-538180155470775)]
def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 12, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done
def boxR11RR : Box := [(60720540704910780,61310060517579817),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-807270233206162,-538180155470775)]
def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 9 .terminal)⟩] .done
def boxR12 : Box := [(61015300611245298,61310060517579817),(332489174345336692,334257733783343802),(3094979016512442,3537118876014220),(-1019886297514230,-679924198342820),(-3767261088295421,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3702731351106634),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR13 : Box := [(60720540704910780,61015300611245298),(332489174345336692,334257733783343802),(3094979016512442,3537118876014220),(-1019886297514230,-679924198342820),(-3767261088295421,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3683963950739455),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR14 : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-1359848396685640,-1019886297514230),(-3767261088295421,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3807164422145803),(-2039772595028460,-1699810495857050),(-538180155470775,0)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 12]⟩,.terminal⟩] .done
def boxR15 : Box := [(60720540704910780,61310060517579817),(336026293221350912,339563412097365133),(2652839157010665,3537118876014220),(-679924198342820,0),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2421636680528882),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def boxR15L : Box := [(60720540704910780,61310060517579817),(336026293221350912,339563412097365133),(2652839157010665,3094979016512442),(-679924198342820,0),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2421636680528882),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR15L : FullHigh.Rule := .corner [⟨⟨2324031431324416,[4, 12, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨38500818951297280,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨31232743655306240,[0, 2, 10, 1, 4, 12]⟩,.terminal⟩] .done
def boxR15R : Box := [(60720540704910780,61310060517579817),(336026293221350912,339563412097365133),(3094979016512442,3537118876014220),(-679924198342820,0),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2421636680528882),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def boxR15RL : Box := [(60720540704910780,61015300611245298),(336026293221350912,339563412097365133),(3094979016512442,3537118876014220),(-679924198342820,0),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2421636680528882),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR15RL : FullHigh.Rule := .corner [⟨⟨2324031431324416,[4, 12, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨38500818951297280,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨31232743655306240,[0, 2, 10, 1, 4, 12]⟩,.terminal⟩] (.branch (2,3) .done (.branch (0,3) .done (.branch (0,1) .done .done)))
def boxR15RR : Box := [(61015300611245298,61310060517579817),(336026293221350912,339563412097365133),(3094979016512442,3537118876014220),(-679924198342820,0),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2421636680528882),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def boxR15RRL : Box := [(61015300611245298,61310060517579817),(336026293221350912,339563412097365133),(3094979016512442,3537118876014220),(-679924198342820,0),(-4305441243766195,-3767261088295421),(-6799241983428197,-5439393586742557),(-4305441243766195,-2421636680528882),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR15RRR : Box := [(61015300611245298,61310060517579817),(336026293221350912,339563412097365133),(3094979016512442,3537118876014220),(-679924198342820,0),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2421636680528882),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07L,boxR07L),(ruleR07RL,boxR07RL),(ruleR07RRL,boxR07RRL),(ruleR07RRRL,boxR07RRRL),(ruleR07RRRR,boxR07RRRR),(ruleR08L,boxR08L),(ruleR08R,boxR08R),(ruleR09L,boxR09L),(ruleR09RL,boxR09RL),(ruleR09RRLL,boxR09RRLL),(ruleR09RRLR,boxR09RRLR),(ruleR09RRRL,boxR09RRRL),(ruleR09RRRR,boxR09RRRR),(ruleR10,boxR10),(ruleR11L,boxR11L),(ruleR11RL,boxR11RL),(ruleR11RR,boxR11RR),(ruleR12,boxR12),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15L,boxR15L),(ruleR15RL,boxR15RL),(ruleR15RRL,boxR15RRL),(ruleR15RRR,boxR15RRR)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((513,6474,1,0),boxR00),((513,6474,2,0),boxR01),((513,6503,0,0),boxR02),((513,6509,0,0),boxR03),((513,6660,5,0),boxR04),((513,6676,7,0),boxR05),((513,6683,0,0),boxR06),((513,6712,1,0),boxR07),((513,6712,4,0),boxR08),((513,6817,0,0),boxR10),((513,6855,3,0),boxR11),((513,6882,2,0),boxR12),((513,6882,3,0),boxR13),((513,6885,2,0),boxR14),((513,6889,0,0),boxR15)]
private def batchLook_tailAdaptiveView : List (Later.SourceId × Box) := [((513,6742,0,0),boxR09)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart stationaryView 513 batchLook_stationaryView && CloudMiddle.checkLookupPart tailAdaptiveView 513 batchLook_tailAdaptiveView)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 513 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_tailAdaptiveView : CloudMiddle.checkLookupPart tailAdaptiveView 513 batchLook_tailAdaptiveView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (513,6474,1,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (513,6474,2,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (513,6503,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (513,6509,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (513,6660,5,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (513,6676,7,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (513,6683,0,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit
theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit
theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit
theorem geometryR07RRRL : EfficientHigh.check ruleR07RRRL boxR07RRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR07RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRL boxR07RRRL).symm.trans geometryR07RRRL) hit
theorem geometryR07RRRR : EfficientHigh.check ruleR07RRRR boxR07RRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR07RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRR boxR07RRRR).symm.trans geometryR07RRRR) hit
theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRR 5 hit with left | right
  · exact areaR07RRRL p w left
  · exact areaR07RRRR p w right
theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 0 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right
theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 2 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 0 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right
theorem source_R07 : stationaryView.lookup (513,6712,1,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit
theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 0 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right
theorem source_R08 : stationaryView.lookup (513,6712,4,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit
theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit
theorem geometryR09RRLL : EfficientHigh.check ruleR09RRLL boxR09RRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR09RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLL boxR09RRLL).symm.trans geometryR09RRLL) hit
theorem geometryR09RRLR : EfficientHigh.check ruleR09RRLR boxR09RRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR09RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLR boxR09RRLR).symm.trans geometryR09RRLR) hit
theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRL 6 hit with left | right
  · exact areaR09RRLL p w left
  · exact areaR09RRLR p w right
theorem geometryR09RRRL : EfficientHigh.check ruleR09RRRL boxR09RRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR09RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRL boxR09RRRL).symm.trans geometryR09RRRL) hit
theorem geometryR09RRRR : EfficientHigh.check ruleR09RRRR boxR09RRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR09RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRR boxR09RRRR).symm.trans geometryR09RRRR) hit
theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRR 6 hit with left | right
  · exact areaR09RRRL p w left
  · exact areaR09RRRR p w right
theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 7 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right
theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 8 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 0 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right
theorem source_R09 : tailAdaptiveView.lookup (513,6742,0,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_tailAdaptiveView 0 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (513,6817,0,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit
theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit
theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit
theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 0 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right
theorem source_R11 : stationaryView.lookup (513,6855,3,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (513,6882,2,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (513,6882,3,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (513,6885,2,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := CloudMiddle.rule_of_checkRules batchRulesOK 27 rfl
theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit
theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 28 rfl
theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit
theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 29 rfl
theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit
theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 30 rfl
theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit
theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 4 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right
theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 0 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right
theorem source_R15 : stationaryView.lookup (513,6889,0,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
end FifthStrict.CloudMiddle.LateFirstP0513B005
