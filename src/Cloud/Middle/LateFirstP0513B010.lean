import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0513B010
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-3863684957757274,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(-6799241983428197,-6119317785085377),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,-1073661754044828),(-2719696793371279,-1359848396685640),(-1388894272410373,0)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(61310060517579817,62489100142917890),(328952055469322472,332489174345336692),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,-1403382172267638),(-2719696793371279,-1359848396685640),(-1350091258020949,0)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR03 : Box := [(61310060517579817,62489100142917890),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,-1376805890434569),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR04 : Box := [(61310060517579817,62489100142917890),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,-1376805890434569),(-1359848396685640,0),(-1957709713986372,0)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR05 : Box := [(61310060517579817,62489100142917890),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-1498934865417573),(-2719696793371279,0),(-1845391380431633,0)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR06 : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-3846720438392924,-2152720621883098),(-2719696793371279,0),(-1946194910459112,0)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 5, 4]⟩,.terminal⟩] .done
def boxR07 : Box := [(61310060517579817,61899580330248853),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(-5439393586742557,-5099431487571148),(-2152720621883098,-1614540466412324),(-8839014578456656,-8159090380113836),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 3, 4, 0, 6, 2]⟩,.terminal⟩] .done
def boxR08 : Box := [(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(-5099431487571148,-4759469388399738),(-2152720621883098,-1883630544147711),(-6799241983428197,-5439393586742557),(-2690900777353873,-2232751388701321),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨28042272677402624,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨44015321360525312,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done
def boxR09 : Box := [(61310060517579817,61899580330248853),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(-5099431487571148,-4759469388399738),(-1883630544147711,-1614540466412324),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨28237247466638080,[2, 1, 11, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨43820346571289856,[0, 2, 10, 1, 11, 3, 4]⟩,.terminal⟩] .done
def boxR10 : Box := [(61899580330248853,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-5099431487571148,-4759469388399738),(-1883630544147711,-1614540466412324),(-6799241983428197,-5747730193358671),(-3744439007111728,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨40434467569985536,[0, 2, 7, 1, 11, 3, 4]⟩,.terminal⟩,⟨⟨31623126467942400,[1, 3, 4, 0, 9, 2, 7]⟩,.terminal⟩] .done
def boxR11 : Box := [(61899580330248853,62489100142917890),(336026293221350912,339563412097365133),(0,3537118876014220),(-5099431487571148,-4759469388399738),(-1883630544147711,-1614540466412324),(-6799241983428197,-5439393586742557),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def boxR11L : Box := [(61899580330248853,62489100142917890),(336026293221350912,339563412097365133),(0,3537118876014220),(-5099431487571148,-4759469388399738),(-1883630544147711,-1749085505280018),(-6799241983428197,-5439393586742557),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def boxR11LL : Box := [(61899580330248853,62194340236583371),(336026293221350912,339563412097365133),(0,3537118876014220),(-5099431487571148,-4759469388399738),(-1883630544147711,-1749085505280018),(-6799241983428197,-5439393586742557),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def boxR11LLL : Box := [(61899580330248853,62194340236583371),(336026293221350912,339563412097365133),(0,3537118876014220),(-5099431487571148,-4929450437985443),(-1883630544147711,-1749085505280018),(-6799241983428197,-5439393586742557),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def boxR11LLLL : Box := [(61899580330248853,62194340236583371),(336026293221350912,337794852659358022),(0,3537118876014220),(-5099431487571148,-4929450437985443),(-1883630544147711,-1749085505280018),(-6799241983428197,-5439393586742557),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def boxR11LLLLL : Box := [(61899580330248853,62194340236583371),(336026293221350912,337794852659358022),(0,1768559438007110),(-5099431487571148,-4929450437985443),(-1883630544147711,-1749085505280018),(-6799241983428197,-5439393586742557),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR11LLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR11LLLLR : Box := [(61899580330248853,62194340236583371),(336026293221350912,337794852659358022),(1768559438007110,3537118876014220),(-5099431487571148,-4929450437985443),(-1883630544147711,-1749085505280018),(-6799241983428197,-5439393586742557),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR11LLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done
def boxR11LLLR : Box := [(61899580330248853,62194340236583371),(337794852659358022,339563412097365133),(0,3537118876014220),(-5099431487571148,-4929450437985443),(-1883630544147711,-1749085505280018),(-6799241983428197,-5439393586742557),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR11LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done
def boxR11LLR : Box := [(61899580330248853,62194340236583371),(336026293221350912,339563412097365133),(0,3537118876014220),(-4929450437985443,-4759469388399738),(-1883630544147711,-1749085505280018),(-6799241983428197,-5439393586742557),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨21857250557288448,[8, 4, 12, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨30611192837577472,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨19589150643062016,[2, 1, 8, 4, 12, 0]⟩,.terminal⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)
def boxR11LR : Box := [(62194340236583371,62489100142917890),(336026293221350912,339563412097365133),(0,3537118876014220),(-5099431487571148,-4759469388399738),(-1883630544147711,-1749085505280018),(-6799241983428197,-5439393586742557),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def boxR11LRL : Box := [(62194340236583371,62489100142917890),(336026293221350912,339563412097365133),(0,3537118876014220),(-5099431487571148,-4929450437985443),(-1883630544147711,-1749085505280018),(-6799241983428197,-5439393586742557),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def boxR11LRLL : Box := [(62194340236583371,62489100142917890),(336026293221350912,337794852659358022),(0,3537118876014220),(-5099431487571148,-4929450437985443),(-1883630544147711,-1749085505280018),(-6799241983428197,-5439393586742557),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def boxR11LRLLL : Box := [(62194340236583371,62489100142917890),(336026293221350912,337794852659358022),(0,1768559438007110),(-5099431487571148,-4929450437985443),(-1883630544147711,-1749085505280018),(-6799241983428197,-5439393586742557),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR11LRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR11LRLLR : Box := [(62194340236583371,62489100142917890),(336026293221350912,337794852659358022),(1768559438007110,3537118876014220),(-5099431487571148,-4929450437985443),(-1883630544147711,-1749085505280018),(-6799241983428197,-5439393586742557),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR11LRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done
def boxR11LRLR : Box := [(62194340236583371,62489100142917890),(337794852659358022,339563412097365133),(0,3537118876014220),(-5099431487571148,-4929450437985443),(-1883630544147711,-1749085505280018),(-6799241983428197,-5439393586742557),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR11LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done
def boxR11LRR : Box := [(62194340236583371,62489100142917890),(336026293221350912,339563412097365133),(0,3537118876014220),(-4929450437985443,-4759469388399738),(-1883630544147711,-1749085505280018),(-6799241983428197,-5439393586742557),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨21239466696916224,[8, 4, 12, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨31531240865801472,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨19286886475210240,[2, 1, 8, 4, 12, 0]⟩,.terminal⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)
def boxR11R : Box := [(61899580330248853,62489100142917890),(336026293221350912,339563412097365133),(0,3537118876014220),(-5099431487571148,-4759469388399738),(-1749085505280018,-1614540466412324),(-6799241983428197,-5439393586742557),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done
def boxR12 : Box := [(61899580330248853,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-5099431487571148,-4759469388399738),(-1883630544147711,-1614540466412324),(-6799241983428197,-5439393586742557),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def boxR12L : Box := [(61899580330248853,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-5099431487571148,-4759469388399738),(-1883630544147711,-1749085505280018),(-6799241983428197,-5439393586742557),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def boxR12LL : Box := [(61899580330248853,62194340236583371),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-5099431487571148,-4759469388399738),(-1883630544147711,-1749085505280018),(-6799241983428197,-5439393586742557),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def boxR12LLL : Box := [(61899580330248853,62194340236583371),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-5099431487571148,-4929450437985443),(-1883630544147711,-1749085505280018),(-6799241983428197,-5439393586742557),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨37277532803811584,[0, 2, 7, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨34780061234116352,[8, 4, 0, 9, 2, 7, 1]⟩,.terminal⟩] .done
def boxR12LLR : Box := [(61899580330248853,62194340236583371),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-4929450437985443,-4759469388399738),(-1883630544147711,-1749085505280018),(-6799241983428197,-5439393586742557),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def boxR12LLRL : Box := [(61899580330248853,62194340236583371),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(-4929450437985443,-4759469388399738),(-1883630544147711,-1749085505280018),(-6799241983428197,-5439393586742557),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def boxR12LLRLL : Box := [(61899580330248853,62194340236583371),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4929450437985443,-4759469388399738),(-1883630544147711,-1749085505280018),(-6799241983428197,-5439393586742557),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def boxR12LLRLLL : Box := [(61899580330248853,62194340236583371),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4929450437985443,-4844459913192591),(-1883630544147711,-1749085505280018),(-6799241983428197,-5439393586742557),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def boxR12LLRLLLL : Box := [(61899580330248853,62194340236583371),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4929450437985443,-4844459913192591),(-1883630544147711,-1749085505280018),(-6799241983428197,-6119317785085377),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR12LLRLLLL : FullHigh.Rule := .corner [⟨⟨35689066414778112,[0, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨36368527623149824,[8, 4, 0, 9, 2, 7, 1]⟩,.terminal⟩] .done
def boxR12LLRLLLR : Box := [(61899580330248853,62194340236583371),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4929450437985443,-4844459913192591),(-1883630544147711,-1749085505280018),(-6119317785085377,-5439393586742557),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR12LLRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done
def boxR12LLRLLR : Box := [(61899580330248853,62194340236583371),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4844459913192591,-4759469388399738),(-1883630544147711,-1749085505280018),(-6799241983428197,-5439393586742557),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def boxR12LLRLLRL : Box := [(61899580330248853,62194340236583371),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4844459913192591,-4759469388399738),(-1883630544147711,-1749085505280018),(-6799241983428197,-6119317785085377),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR12LLRLLRL : FullHigh.Rule := .corner [⟨⟨42187087872326656,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨14818861668309760,[0, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨15051644497291520,[8, 4, 0, 9, 2, 7, 1]⟩,.terminal⟩] .done
def boxR12LLRLLRR : Box := [(61899580330248853,62194340236583371),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4844459913192591,-4759469388399738),(-1883630544147711,-1749085505280018),(-6119317785085377,-5439393586742557),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR12LLRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done
def boxR12LLRLR : Box := [(61899580330248853,62194340236583371),(336026293221350912,337794852659358022),(5305678314021330,7074237752028440),(-4929450437985443,-4759469388399738),(-1883630544147711,-1749085505280018),(-6799241983428197,-5439393586742557),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR12LLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done
def boxR12LLRR : Box := [(61899580330248853,62194340236583371),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-4929450437985443,-4759469388399738),(-1883630544147711,-1749085505280018),(-6799241983428197,-5439393586742557),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR12LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done
def boxR12LR : Box := [(62194340236583371,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-5099431487571148,-4759469388399738),(-1883630544147711,-1749085505280018),(-6799241983428197,-5439393586742557),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR12LR : FullHigh.Rule := .corner [⟨⟨55383123973315072,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨8651963655915520,[0, 2, 7, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨8022506408697344,[8, 4, 0, 9, 2, 7, 1]⟩,.terminal⟩] .done
def boxR12R : Box := [(61899580330248853,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-5099431487571148,-4759469388399738),(-1749085505280018,-1614540466412324),(-6799241983428197,-5439393586742557),(-3229080932824647,-2260244243130552),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done
def boxR13 : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-1883630544147711,-1614540466412324),(-6799241983428197,-5439393586742557),(-4106385743116121,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨14512077481213952,[3, 4, 12, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨41288607367518720,[0, 2, 7, 1, 11, 3, 4]⟩,.terminal⟩,⟨⟨16256909189195264,[1, 3, 4, 0, 9, 2, 7]⟩,.terminal⟩] .done
def boxR14 : Box := [(61310060517579817,61899580330248853),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4419507289228328,-4079545190056918),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-679924198342820,0),(-1076360310941549,0)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨892171730393600,[10, 1, 11, 8, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨27792862166639360,[3, 4, 12, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨43372560140894976,[10, 1, 11, 5, 0, 6, 2]⟩,.terminal⟩] .done
def boxR15 : Box := [(61310060517579817,61899580330248853),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-2152720621883098,-1883630544147711),(-6799241983428197,-5439393586742557),(-4174302187224689,-3229080932824647),(-1359848396685640,0),(-1076360310941549,-47672583639552)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10,boxR10),(ruleR11LLLLL,boxR11LLLLL),(ruleR11LLLLR,boxR11LLLLR),(ruleR11LLLR,boxR11LLLR),(ruleR11LLR,boxR11LLR),(ruleR11LRLLL,boxR11LRLLL),(ruleR11LRLLR,boxR11LRLLR),(ruleR11LRLR,boxR11LRLR),(ruleR11LRR,boxR11LRR),(ruleR11R,boxR11R),(ruleR12LLL,boxR12LLL),(ruleR12LLRLLLL,boxR12LLRLLLL),(ruleR12LLRLLLR,boxR12LLRLLLR),(ruleR12LLRLLRL,boxR12LLRLLRL),(ruleR12LLRLLRR,boxR12LLRLLRR),(ruleR12LLRLR,boxR12LLRLR),(ruleR12LLRR,boxR12LLRR),(ruleR12LR,boxR12LR),(ruleR12R,boxR12R),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((513,9577,9,0),boxR00),((513,9578,4,0),boxR01),((513,9590,4,0),boxR02),((513,9590,5,0),boxR03),((513,9590,6,0),boxR04),((513,9590,7,0),boxR05),((513,9590,18,0),boxR06),((513,9599,2,0),boxR07),((513,9611,2,0),boxR08),((513,9613,12,0),boxR09),((513,9615,9,0),boxR10),((513,9615,11,0),boxR11),((513,9615,13,0),boxR12),((513,9630,5,0),boxR13),((513,9633,21,0),boxR14),((513,9634,1,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 513 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 513 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (513,9577,9,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (513,9578,4,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (513,9590,4,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (513,9590,5,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (513,9590,6,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (513,9590,7,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (513,9590,18,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (513,9599,2,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (513,9611,2,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (513,9613,12,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (513,9615,9,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11LLLLL : EfficientHigh.check ruleR11LLLLL boxR11LLLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR11LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLLLL boxR11LLLLL).symm.trans geometryR11LLLLL) hit
theorem geometryR11LLLLR : EfficientHigh.check ruleR11LLLLR boxR11LLLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR11LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLLLR boxR11LLLLR).symm.trans geometryR11LLLLR) hit
theorem areaR11LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LLLL 2 hit with left | right
  · exact areaR11LLLLL p w left
  · exact areaR11LLLLR p w right
theorem geometryR11LLLR : EfficientHigh.check ruleR11LLLR boxR11LLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR11LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLLR boxR11LLLR).symm.trans geometryR11LLLR) hit
theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LLL 1 hit with left | right
  · exact areaR11LLLL p w left
  · exact areaR11LLLR p w right
theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit
theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 3 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right
theorem geometryR11LRLLL : EfficientHigh.check ruleR11LRLLL boxR11LRLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR11LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRLLL boxR11LRLLL).symm.trans geometryR11LRLLL) hit
theorem geometryR11LRLLR : EfficientHigh.check ruleR11LRLLR boxR11LRLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR11LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRLLR boxR11LRLLR).symm.trans geometryR11LRLLR) hit
theorem areaR11LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRLL 2 hit with left | right
  · exact areaR11LRLLL p w left
  · exact areaR11LRLLR p w right
theorem geometryR11LRLR : EfficientHigh.check ruleR11LRLR boxR11LRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR11LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRLR boxR11LRLR).symm.trans geometryR11LRLR) hit
theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRL 1 hit with left | right
  · exact areaR11LRLL p w left
  · exact areaR11LRLR p w right
theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit
theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 3 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right
theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 0 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right
theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right
theorem source_R11 : stationaryView.lookup (513,9615,11,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit
theorem geometryR12LLRLLLL : EfficientHigh.check ruleR12LLRLLLL boxR12LLRLLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR12LLRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLRLLLL boxR12LLRLLLL).symm.trans geometryR12LLRLLLL) hit
theorem geometryR12LLRLLLR : EfficientHigh.check ruleR12LLRLLLR boxR12LLRLLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR12LLRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLRLLLR boxR12LLRLLLR).symm.trans geometryR12LLRLLLR) hit
theorem areaR12LLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LLRLLL 5 hit with left | right
  · exact areaR12LLRLLLL p w left
  · exact areaR12LLRLLLR p w right
theorem geometryR12LLRLLRL : EfficientHigh.check ruleR12LLRLLRL boxR12LLRLLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR12LLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLRLLRL boxR12LLRLLRL).symm.trans geometryR12LLRLLRL) hit
theorem geometryR12LLRLLRR : EfficientHigh.check ruleR12LLRLLRR boxR12LLRLLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR12LLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLRLLRR boxR12LLRLLRR).symm.trans geometryR12LLRLLRR) hit
theorem areaR12LLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LLRLLR 5 hit with left | right
  · exact areaR12LLRLLRL p w left
  · exact areaR12LLRLLRR p w right
theorem areaR12LLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LLRLL 3 hit with left | right
  · exact areaR12LLRLLL p w left
  · exact areaR12LLRLLR p w right
theorem geometryR12LLRLR : EfficientHigh.check ruleR12LLRLR boxR12LLRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR12LLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLRLR boxR12LLRLR).symm.trans geometryR12LLRLR) hit
theorem areaR12LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LLRL 2 hit with left | right
  · exact areaR12LLRLL p w left
  · exact areaR12LLRLR p w right
theorem geometryR12LLRR : EfficientHigh.check ruleR12LLRR boxR12LLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR12LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLRR boxR12LLRR).symm.trans geometryR12LLRR) hit
theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LLR 1 hit with left | right
  · exact areaR12LLRL p w left
  · exact areaR12LLRR p w right
theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 3 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right
theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 27 rfl
theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit
theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 0 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right
theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := CloudMiddle.rule_of_checkRules batchRulesOK 28 rfl
theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right
theorem source_R12 : stationaryView.lookup (513,9615,13,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 29 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (513,9630,5,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 30 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (513,9633,21,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 31 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (513,9634,1,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0513B010
