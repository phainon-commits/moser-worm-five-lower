import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0065B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,61310060517579817),(56593902016227522,70742377520284402),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def boxR00L : Box := [(56593902016227524,61310060517579817),(56593902016227522,70742377520284402),(7074237752028440,10611356628042660),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def boxR00LL : Box := [(56593902016227524,61310060517579817),(56593902016227522,70742377520284402),(7074237752028440,8842797190035550),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def boxR00LLL : Box := [(56593902016227524,58951981266903670),(56593902016227522,70742377520284402),(7074237752028440,8842797190035550),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨11459872200523776,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨39458083297724672,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨21139638539679488,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done
def boxR00LLR : Box := [(58951981266903670,61310060517579817),(56593902016227522,70742377520284402),(7074237752028440,8842797190035550),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 7, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR00LR : Box := [(56593902016227524,61310060517579817),(56593902016227522,70742377520284402),(8842797190035550,10611356628042660),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR00LR : FullHigh.Rule := .corner [⟨⟨11459872200523776,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨39458083297724672,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨21139638539679488,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done
def boxR00R : Box := [(56593902016227524,61310060517579817),(56593902016227522,70742377520284402),(10611356628042660,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨11459872200523776,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨39458083297724672,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨21139638539679488,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done
def boxR01 : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def boxR01L : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(7074237752028440,10611356628042660),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def boxR01LL : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(7074237752028440,8842797190035550),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def boxR01LLL : Box := [(56593902016227524,58951981266903670),(70742377520284402,84890853024341283),(7074237752028440,8842797190035550),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨11459872200523776,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨39458083297724672,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨21139638539679488,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done
def boxR01LLR : Box := [(58951981266903670,61310060517579817),(70742377520284402,84890853024341283),(7074237752028440,8842797190035550),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def boxR01LLRL : Box := [(58951981266903670,61310060517579817),(70742377520284402,77816615272312842),(7074237752028440,8842797190035550),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def boxR01LLRLL : Box := [(58951981266903670,60131020892241743),(70742377520284402,77816615272312842),(7074237752028440,8842797190035550),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR01LLRLL : FullHigh.Rule := .corner [⟨⟨11459872200523776,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨39458083297724672,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨21139638539679488,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done
def boxR01LLRLR : Box := [(60131020892241743,61310060517579817),(70742377520284402,77816615272312842),(7074237752028440,8842797190035550),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def boxR01LLRLRL : Box := [(60131020892241743,61310060517579817),(70742377520284402,77816615272312842),(7074237752028440,7958517471031995),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def boxR01LLRLRLL : Box := [(60131020892241743,61310060517579817),(70742377520284402,77816615272312842),(7074237752028440,7958517471031995),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR01LLRLRLL : FullHigh.Rule := .corner [⟨⟨10749871460891392,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨39051831676838144,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨22255890900198400,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done
def boxR01LLRLRLR : Box := [(60131020892241743,61310060517579817),(70742377520284402,77816615272312842),(7074237752028440,7958517471031995),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR01LLRLRLR : FullHigh.Rule := .corner [⟨⟨41038978265064704,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨30308909495629056,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨709706277234176,[0, 5, 1, 11, 4]⟩,.terminal⟩] .done
def boxR01LLRLRR : Box := [(60131020892241743,61310060517579817),(70742377520284402,77816615272312842),(7958517471031995,8842797190035550),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR01LLRLRR : FullHigh.Rule := .corner [⟨⟨11459872200523776,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨39458083297724672,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨21139638539679488,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done
def boxR01LLRR : Box := [(58951981266903670,61310060517579817),(77816615272312842,84890853024341283),(7074237752028440,8842797190035550),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def boxR01LLRRL : Box := [(58951981266903670,60131020892241743),(77816615272312842,84890853024341283),(7074237752028440,8842797190035550),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR01LLRRL : FullHigh.Rule := .corner [⟨⟨11459872200523776,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨39458083297724672,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨21139638539679488,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done
def boxR01LLRRR : Box := [(60131020892241743,61310060517579817),(77816615272312842,84890853024341283),(7074237752028440,8842797190035550),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def boxR01LLRRRL : Box := [(60131020892241743,61310060517579817),(77816615272312842,84890853024341283),(7074237752028440,7958517471031995),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def boxR01LLRRRLL : Box := [(60131020892241743,61310060517579817),(77816615272312842,84890853024341283),(7074237752028440,7958517471031995),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR01LLRRRLL : FullHigh.Rule := .corner [⟨⟨10749871460891392,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨39051831676838144,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨22255890900198400,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done
def boxR01LLRRRLR : Box := [(60131020892241743,61310060517579817),(77816615272312842,84890853024341283),(7074237752028440,7958517471031995),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR01LLRRRLR : FullHigh.Rule := .corner [⟨⟨26967571906541568,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨35277020163621632,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨9813001967764736,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done
def boxR01LLRRRR : Box := [(60131020892241743,61310060517579817),(77816615272312842,84890853024341283),(7958517471031995,8842797190035550),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR01LLRRRR : FullHigh.Rule := .corner [⟨⟨11459872200523776,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨39458083297724672,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨21139638539679488,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done
def boxR01LR : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(8842797190035550,10611356628042660),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR01LR : FullHigh.Rule := .corner [⟨⟨11459872200523776,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨39458083297724672,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨21139638539679488,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done
def boxR01R : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(10611356628042660,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨11459872200523776,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨39458083297724672,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨21139638539679488,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done
def boxR02 : Box := [(56593902016227524,61310060517579817),(56593902016227522,84890853024341283),(0,28296951008113761),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR02L : Box := [(56593902016227524,58951981266903670),(56593902016227522,84890853024341283),(0,28296951008113761),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨42060854469202432,[2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨29996739568725504,[2, 1, 4, 0]⟩,.terminal⟩] .done
def boxR02R : Box := [(58951981266903670,61310060517579817),(56593902016227522,84890853024341283),(0,28296951008113761),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨49389478805551616,[2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨22668115232376320,[2, 1, 4, 0]⟩,.terminal⟩] .done
def boxR03 : Box := [(56593902016227524,66026219018932111),(56593902016227522,84890853024341283),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-16593975436800317,0)]
def boxR03L : Box := [(56593902016227524,66026219018932111),(56593902016227522,84890853024341283),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-16593975436800317,0)]
def boxR03LL : Box := [(56593902016227524,66026219018932111),(56593902016227522,84890853024341283),(0,28296951008113761),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-16593975436800317,0)]
def boxR03LLL : Box := [(56593902016227524,61310060517579817),(56593902016227522,84890853024341283),(0,28296951008113761),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-16593975436800317,0)]
def boxR03LLLL : Box := [(56593902016227524,61310060517579817),(56593902016227522,84890853024341283),(0,28296951008113761),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-16593975436800317,-8296987718400159)]
def ruleR03LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 10, 1, 7, 4, 0]⟩,(.cut 3 6 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR03LLLR : Box := [(56593902016227524,61310060517579817),(56593902016227522,84890853024341283),(0,28296951008113761),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8296987718400159,0)]
def boxR03LLLRL : Box := [(56593902016227524,58951981266903670),(56593902016227522,84890853024341283),(0,28296951008113761),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8296987718400159,0)]
def ruleR03LLLRL : FullHigh.Rule := .corner [⟨⟨42060854469202432,[2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨29996739568725504,[2, 1, 4, 0]⟩,.terminal⟩] .done
def boxR03LLLRR : Box := [(58951981266903670,61310060517579817),(56593902016227522,84890853024341283),(0,28296951008113761),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8296987718400159,0)]
def ruleR03LLLRR : FullHigh.Rule := .corner [⟨⟨49389478805551616,[2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨22668115232376320,[2, 1, 4, 0]⟩,.terminal⟩] .done
def boxR03LLR : Box := [(61310060517579817,66026219018932111),(56593902016227522,84890853024341283),(0,28296951008113761),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-16593975436800317,0)]
def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨49389478805551616,[2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨22668115232376320,[2, 1, 4, 0]⟩,.terminal⟩] (.branch (0,1) (.branch (0,0) .done .done) .done)
def boxR03LR : Box := [(56593902016227524,66026219018932111),(56593902016227522,84890853024341283),(0,28296951008113761),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-16593975436800317,0)]
def ruleR03LR : FullHigh.Rule := .corner [⟨⟨49389478805551616,[2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨22668115232376320,[2, 1, 4, 0]⟩,.terminal⟩] .done
def boxR03R : Box := [(56593902016227524,66026219018932111),(56593902016227522,84890853024341283),(0,28296951008113761),(0,2719696793371278),(-1076360310941549,0),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-16593975436800317,0)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨49389478805551616,[2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨22668115232376320,[2, 1, 4, 0]⟩,.terminal⟩] .done
def boxR04 : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-16593975436800317,0)]
def boxR04L : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-16593975436800317,0)]
def boxR04LL : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-16593975436800317,0)]
def boxR04LLL : Box := [(56593902016227524,61310060517579817),(84890853024341283,113187804032455044),(0,28296951008113761),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-16593975436800317,0)]
def boxR04LLLL : Box := [(56593902016227524,61310060517579817),(84890853024341283,113187804032455044),(0,28296951008113761),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-16593975436800317,-8296987718400159)]
def ruleR04LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 0]⟩,.terminal⟩] .done
def boxR04LLLR : Box := [(56593902016227524,61310060517579817),(84890853024341283,113187804032455044),(0,28296951008113761),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8296987718400159,0)]
def boxR04LLLRL : Box := [(56593902016227524,58951981266903670),(84890853024341283,113187804032455044),(0,28296951008113761),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8296987718400159,0)]
def ruleR04LLLRL : FullHigh.Rule := .corner [⟨⟨42060854469202432,[2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨29996739568725504,[2, 1, 4, 0]⟩,.terminal⟩] .done
def boxR04LLLRR : Box := [(58951981266903670,61310060517579817),(84890853024341283,113187804032455044),(0,28296951008113761),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8296987718400159,0)]
def ruleR04LLLRR : FullHigh.Rule := .corner [⟨⟨49389478805551616,[2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨22668115232376320,[2, 1, 4, 0]⟩,.terminal⟩] .done
def boxR04LLR : Box := [(61310060517579817,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-16593975436800317,0)]
def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨49389478805551616,[2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨22668115232376320,[2, 1, 4, 0]⟩,.terminal⟩] (.branch (0,1) (.branch (0,0) .done .done) .done)
def boxR04LR : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-16593975436800317,0)]
def ruleR04LR : FullHigh.Rule := .corner [⟨⟨49389478805551616,[2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨22668115232376320,[2, 1, 4, 0]⟩,.terminal⟩] .done
def boxR04R : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(0,2719696793371278),(-1076360310941549,0),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-16593975436800317,0)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨49389478805551616,[2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨22668115232376320,[2, 1, 4, 0]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LLL,boxR00LLL),(ruleR00LLR,boxR00LLR),(ruleR00LR,boxR00LR),(ruleR00R,boxR00R),(ruleR01LLL,boxR01LLL),(ruleR01LLRLL,boxR01LLRLL),(ruleR01LLRLRLL,boxR01LLRLRLL),(ruleR01LLRLRLR,boxR01LLRLRLR),(ruleR01LLRLRR,boxR01LLRLRR),(ruleR01LLRRL,boxR01LLRRL),(ruleR01LLRRRLL,boxR01LLRRRLL),(ruleR01LLRRRLR,boxR01LLRRRLR),(ruleR01LLRRRR,boxR01LLRRRR),(ruleR01LR,boxR01LR),(ruleR01R,boxR01R),(ruleR02L,boxR02L),(ruleR02R,boxR02R),(ruleR03LLLL,boxR03LLLL),(ruleR03LLLRL,boxR03LLLRL),(ruleR03LLLRR,boxR03LLLRR),(ruleR03LLR,boxR03LLR),(ruleR03LR,boxR03LR),(ruleR03R,boxR03R),(ruleR04LLLL,boxR04LLLL),(ruleR04LLLRL,boxR04LLLRL),(ruleR04LLLRR,boxR04LLLRR),(ruleR04LLR,boxR04LLR),(ruleR04LR,boxR04LR),(ruleR04R,boxR04R)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((65,236,2,0),boxR00),((65,236,4,0),boxR01),((65,313,0,0),boxR02),((65,313,1,0),boxR03),((65,313,3,0),boxR04)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 65 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 65 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit
theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 0 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right
theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (65,236,2,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit
theorem geometryR01LLRLL : EfficientHigh.check ruleR01LLRLL boxR01LLRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01LLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLRLL boxR01LLRLL).symm.trans geometryR01LLRLL) hit
theorem geometryR01LLRLRLL : EfficientHigh.check ruleR01LLRLRLL boxR01LLRLRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01LLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLRLRLL boxR01LLRLRLL).symm.trans geometryR01LLRLRLL) hit
theorem geometryR01LLRLRLR : EfficientHigh.check ruleR01LLRLRLR boxR01LLRLRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01LLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLRLRLR boxR01LLRLRLR).symm.trans geometryR01LLRLRLR) hit
theorem areaR01LLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLRLRL 3 hit with left | right
  · exact areaR01LLRLRLL p w left
  · exact areaR01LLRLRLR p w right
theorem geometryR01LLRLRR : EfficientHigh.check ruleR01LLRLRR boxR01LLRLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR01LLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLRLRR boxR01LLRLRR).symm.trans geometryR01LLRLRR) hit
theorem areaR01LLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLRLR 2 hit with left | right
  · exact areaR01LLRLRL p w left
  · exact areaR01LLRLRR p w right
theorem areaR01LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLRL 0 hit with left | right
  · exact areaR01LLRLL p w left
  · exact areaR01LLRLR p w right
theorem geometryR01LLRRL : EfficientHigh.check ruleR01LLRRL boxR01LLRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR01LLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLRRL boxR01LLRRL).symm.trans geometryR01LLRRL) hit
theorem geometryR01LLRRRLL : EfficientHigh.check ruleR01LLRRRLL boxR01LLRRRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR01LLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLRRRLL boxR01LLRRRLL).symm.trans geometryR01LLRRRLL) hit
theorem geometryR01LLRRRLR : EfficientHigh.check ruleR01LLRRRLR boxR01LLRRRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR01LLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLRRRLR boxR01LLRRRLR).symm.trans geometryR01LLRRRLR) hit
theorem areaR01LLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLRRRL 3 hit with left | right
  · exact areaR01LLRRRLL p w left
  · exact areaR01LLRRRLR p w right
theorem geometryR01LLRRRR : EfficientHigh.check ruleR01LLRRRR boxR01LLRRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR01LLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLRRRR boxR01LLRRRR).symm.trans geometryR01LLRRRR) hit
theorem areaR01LLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLRRR 2 hit with left | right
  · exact areaR01LLRRRL p w left
  · exact areaR01LLRRRR p w right
theorem areaR01LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLRR 0 hit with left | right
  · exact areaR01LLRRL p w left
  · exact areaR01LLRRR p w right
theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLR 1 hit with left | right
  · exact areaR01LLRL p w left
  · exact areaR01LLRR p w right
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 0 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right
theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (65,236,4,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : stationaryView.lookup (65,313,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03LLLL : EfficientHigh.check ruleR03LLLL boxR03LLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR03LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLLL boxR03LLLL).symm.trans geometryR03LLLL) hit
theorem geometryR03LLLRL : EfficientHigh.check ruleR03LLLRL boxR03LLLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR03LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLLRL boxR03LLLRL).symm.trans geometryR03LLLRL) hit
theorem geometryR03LLLRR : EfficientHigh.check ruleR03LLLRR boxR03LLLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR03LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLLRR boxR03LLLRR).symm.trans geometryR03LLLRR) hit
theorem areaR03LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LLLR 0 hit with left | right
  · exact areaR03LLLRL p w left
  · exact areaR03LLLRR p w right
theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LLL 8 hit with left | right
  · exact areaR03LLLL p w left
  · exact areaR03LLLR p w right
theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 0 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right
theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 3 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : stationaryView.lookup (65,313,1,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04LLLL : EfficientHigh.check ruleR04LLLL boxR04LLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR04LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLL boxR04LLLL).symm.trans geometryR04LLLL) hit
theorem geometryR04LLLRL : EfficientHigh.check ruleR04LLLRL boxR04LLLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR04LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLRL boxR04LLLRL).symm.trans geometryR04LLLRL) hit
theorem geometryR04LLLRR : EfficientHigh.check ruleR04LLLRR boxR04LLLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR04LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLRR boxR04LLLRR).symm.trans geometryR04LLLRR) hit
theorem areaR04LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLLR 0 hit with left | right
  · exact areaR04LLLRL p w left
  · exact areaR04LLLRR p w right
theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLL 8 hit with left | right
  · exact areaR04LLLL p w left
  · exact areaR04LLLR p w right
theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 0 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right
theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 27 rfl
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 3 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 28 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : stationaryView.lookup (65,313,3,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
end FifthStrict.CloudMiddle.LateFirstP0065B000
