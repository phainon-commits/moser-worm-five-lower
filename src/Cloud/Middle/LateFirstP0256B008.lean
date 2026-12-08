import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0256B008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,73100456770960552),(155633230544625685,156517510263629240),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-14327869308394778,-12916323731298583),(-1359848396685640,0),(-2152720621883098,-923164424865032)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4]⟩,.terminal⟩] .done
def boxR01 : Box := [(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-15069044353181680,-13992684042240132),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def boxR01L : Box := [(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-15069044353181680,-14530864197710906),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨44500175528769280,[0, 8, 5, 1, 6]⟩,.terminal⟩,⟨⟨27557418509158656,[0, 8, 1, 6]⟩,.terminal⟩] .done
def boxR01R : Box := [(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-14530864197710906,-13992684042240132),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def boxR01RL : Box := [(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-9518938776799475,-8839014578456656),(-14530864197710906,-13992684042240132),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def boxR01RLL : Box := [(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-9518938776799475,-9178976677628066),(-14530864197710906,-13992684042240132),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def boxR01RLLL : Box := [(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-9518938776799475,-9178976677628066),(-14530864197710906,-13992684042240132),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def boxR01RLLLL : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-9518938776799475,-9178976677628066),(-14530864197710906,-13992684042240132),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def ruleR01RLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 6]⟩,.terminal⟩] .done
def boxR01RLLLR : Box := [(66026219018932111,75458536021636699),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-9518938776799475,-9178976677628066),(-14530864197710906,-13992684042240132),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def boxR01RLLLRL : Box := [(66026219018932111,75458536021636699),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-9518938776799475,-9178976677628066),(-14530864197710906,-13992684042240132),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def ruleR01RLLLRL : FullHigh.Rule := .corner [⟨⟨44500175528769280,[0, 8, 5, 1, 6]⟩,.terminal⟩,⟨⟨27557418509158656,[0, 8, 1, 6]⟩,.terminal⟩] .done
def boxR01RLLLRR : Box := [(66026219018932111,75458536021636699),(160938908858647015,162707468296654125),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-9518938776799475,-9178976677628066),(-14530864197710906,-13992684042240132),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def ruleR01RLLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6]⟩,.terminal⟩] .done
def boxR01RLLR : Box := [(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-9518938776799475,-9178976677628066),(-14530864197710906,-13992684042240132),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def ruleR01RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 12, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR01RLR : Box := [(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-9178976677628066,-8839014578456656),(-14530864197710906,-13992684042240132),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨44500175528769280,[0, 8, 5, 1, 6]⟩,.terminal⟩,⟨⟨27557418509158656,[0, 8, 1, 6]⟩,.terminal⟩] .done
def boxR01RR : Box := [(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-8839014578456656,-8159090380113836),(-14530864197710906,-13992684042240132),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def ruleR01RR : FullHigh.Rule := .corner [⟨⟨44500175528769280,[0, 8, 5, 1, 6]⟩,.terminal⟩,⟨⟨27557418509158656,[0, 8, 1, 6]⟩,.terminal⟩] .done
def boxR02 : Box := [(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-15069044353181680,-13992684042240132),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]
def boxR02L : Box := [(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-15069044353181680,-14530864197710906),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨44500175528769280,[0, 8, 5, 1, 6]⟩,.terminal⟩,⟨⟨27557418509158656,[0, 8, 1, 6]⟩,.terminal⟩] .done
def boxR02R : Box := [(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-14530864197710906,-13992684042240132),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done
def boxR03 : Box := [(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-12132654161579694,-8610882487532389),(-9518938776799475,-8159090380113836),(-15069044353181680,-13992684042240132),(-2719696793371279,0),(-8610882487532389,-6391192258326381)]
def boxR03L : Box := [(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-12132654161579694,-8610882487532389),(-9518938776799475,-8159090380113836),(-15069044353181680,-14530864197710906),(-2719696793371279,0),(-8610882487532389,-6391192258326381)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨44500175528769280,[0, 8, 5, 1, 6]⟩,.terminal⟩,⟨⟨27557418509158656,[0, 8, 1, 6]⟩,.terminal⟩] .done
def boxR03R : Box := [(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-12132654161579694,-8610882487532389),(-9518938776799475,-8159090380113836),(-14530864197710906,-13992684042240132),(-2719696793371279,0),(-8610882487532389,-6391192258326381)]
def boxR03RL : Box := [(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-12132654161579694,-8610882487532389),(-9518938776799475,-8839014578456656),(-14530864197710906,-13992684042240132),(-2719696793371279,0),(-8610882487532389,-6391192258326381)]
def boxR03RLL : Box := [(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-12132654161579694,-8610882487532389),(-9518938776799475,-8839014578456656),(-14530864197710906,-14261774119975519),(-2719696793371279,0),(-8610882487532389,-6391192258326381)]
def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨44500175528769280,[0, 8, 5, 1, 6]⟩,.terminal⟩,⟨⟨27557418509158656,[0, 8, 1, 6]⟩,.terminal⟩] .done
def boxR03RLR : Box := [(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-12132654161579694,-8610882487532389),(-9518938776799475,-8839014578456656),(-14261774119975519,-13992684042240132),(-2719696793371279,0),(-8610882487532389,-6391192258326381)]
def boxR03RLRL : Box := [(66026219018932111,70742377520284405),(155633230544625685,162707468296654125),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-12132654161579694,-8610882487532389),(-9518938776799475,-8839014578456656),(-14261774119975519,-13992684042240132),(-2719696793371279,0),(-8610882487532389,-6391192258326381)]
def ruleR03RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 5, 1, 11, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR03RLRR : Box := [(70742377520284405,75458536021636699),(155633230544625685,162707468296654125),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-12132654161579694,-8610882487532389),(-9518938776799475,-8839014578456656),(-14261774119975519,-13992684042240132),(-2719696793371279,0),(-8610882487532389,-6391192258326381)]
def ruleR03RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 5, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR03RR : Box := [(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-12132654161579694,-8610882487532389),(-8839014578456656,-8159090380113836),(-14530864197710906,-13992684042240132),(-2719696793371279,0),(-8610882487532389,-6391192258326381)]
def ruleR03RR : FullHigh.Rule := .corner [⟨⟨44500175528769280,[0, 8, 5, 1, 6]⟩,.terminal⟩,⟨⟨27557418509158656,[0, 8, 1, 6]⟩,.terminal⟩] .done
def boxR04 : Box := [(66026219018932111,75458536021636699),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12610419068481248,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 11, 6, 0]⟩,.terminal⟩] .done
def boxR05 : Box := [(66026219018932111,75458536021636699),(155633230544625685,157401789982632795),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12542208629389005,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 6, 12, 0]⟩,.terminal⟩] .done
def boxR06 : Box := [(66026219018932111,75458536021636699),(155633230544625685,157401789982632795),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12100482607569580,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨26569288898786816,[8, 5, 1, 6, 12, 0]⟩,.terminal⟩,⟨⟨45066776669918976,[6, 0, 9, 8, 5, 1]⟩,.terminal⟩,⟨⟨421528469222144,[6, 0, 9, 8, 2, 10, 1]⟩,.terminal⟩] .done
def boxR07 : Box := [(66026219018932111,75458536021636699),(155633230544625685,157401789982632795),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-11306494390384460,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 6, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR08 : Box := [(66026219018932111,75458536021636699),(155633230544625685,157401789982632795),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-11407498240523364,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 6, 12, 0]⟩,.terminal⟩] .done
def boxR09 : Box := [(66026219018932111,75458536021636699),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-11663113187885688,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR10 : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-11406033309636573,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-1315027312186152)]
def boxR10L : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-11406033309636573,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-13454503886769358),(-2719696793371279,0),(-4305441243766195,-1315027312186152)]
def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 6]⟩,.terminal⟩] .done
def boxR10R : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-11406033309636573,-8610882487532389),(-9518938776799475,-8159090380113836),(-13454503886769358,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-1315027312186152)]
def boxR10RL : Box := [(66026219018932111,75458536021636699),(155633230544625685,157401789982632795),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-11406033309636573,-8610882487532389),(-9518938776799475,-8159090380113836),(-13454503886769358,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-1315027312186152)]
def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 6]⟩,.terminal⟩] .done
def boxR10RR : Box := [(66026219018932111,75458536021636699),(157401789982632795,159170349420639905),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-11406033309636573,-8610882487532389),(-9518938776799475,-8159090380113836),(-13454503886769358,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-1315027312186152)]
def boxR10RRL : Box := [(66026219018932111,75458536021636699),(157401789982632795,159170349420639905),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-11406033309636573,-8610882487532389),(-9518938776799475,-8839014578456656),(-13454503886769358,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-1315027312186152)]
def boxR10RRLL : Box := [(66026219018932111,70742377520284405),(157401789982632795,159170349420639905),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-11406033309636573,-8610882487532389),(-9518938776799475,-8839014578456656),(-13454503886769358,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-1315027312186152)]
def ruleR10RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] (.branch (2,3) (.branch (2,1) (.branch (2,0) .done (.branch (0,3) .done .done)) .done) .done)
def boxR10RRLR : Box := [(70742377520284405,75458536021636699),(157401789982632795,159170349420639905),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-11406033309636573,-8610882487532389),(-9518938776799475,-8839014578456656),(-13454503886769358,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-1315027312186152)]
def ruleR10RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 5, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR10RRR : Box := [(66026219018932111,75458536021636699),(157401789982632795,159170349420639905),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-11406033309636573,-8610882487532389),(-8839014578456656,-8159090380113836),(-13454503886769358,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-1315027312186152)]
def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 6]⟩,.terminal⟩] .done
def boxR11 : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-16318180760227671,-13598483966856393),(-12259126768331304,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-1315043164856840)]
def boxR11L : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-16318180760227671,-13598483966856393),(-12259126768331304,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-13454503886769358),(-2719696793371279,0),(-4305441243766195,-1315043164856840)]
def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 6]⟩,.terminal⟩] .done
def boxR11R : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-16318180760227671,-13598483966856393),(-12259126768331304,-8610882487532389),(-9518938776799475,-8159090380113836),(-13454503886769358,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-1315043164856840)]
def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR12 : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(-12092216880957490,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-1315043164856840)]
def boxR12L : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(-12092216880957490,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-13454503886769358),(-2719696793371279,0),(-4305441243766195,-1315043164856840)]
def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 6]⟩,.terminal⟩] .done
def boxR12R : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(-12092216880957490,-8610882487532389),(-9518938776799475,-8159090380113836),(-13454503886769358,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-1315043164856840)]
def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR13 : Box := [(69563337894946331,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-10645554035406910,-10494513031680099),(-10878787173485114,-10198862975142295),(-13534599505422216,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4]⟩,.terminal⟩] .done
def boxR14 : Box := [(68384298269608258,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨34471951594097664,[0, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨20397293780522752,[1, 11, 6, 4, 0, 9, 8]⟩,.terminal⟩,⟨⟨17188348663307520,[1, 11, 6, 4, 0, 9, 2]⟩,.terminal⟩] .done
def boxR15 : Box := [(68384298269608258,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨33700068332971008,[0, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨21334099885700352,[0, 8, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨17023425819256576,[0, 2, 1, 11, 6, 4]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01L,boxR01L),(ruleR01RLLLL,boxR01RLLLL),(ruleR01RLLLRL,boxR01RLLLRL),(ruleR01RLLLRR,boxR01RLLLRR),(ruleR01RLLR,boxR01RLLR),(ruleR01RLR,boxR01RLR),(ruleR01RR,boxR01RR),(ruleR02L,boxR02L),(ruleR02R,boxR02R),(ruleR03L,boxR03L),(ruleR03RLL,boxR03RLL),(ruleR03RLRL,boxR03RLRL),(ruleR03RLRR,boxR03RLRR),(ruleR03RR,boxR03RR),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10L,boxR10L),(ruleR10RL,boxR10RL),(ruleR10RRLL,boxR10RRLL),(ruleR10RRLR,boxR10RRLR),(ruleR10RRR,boxR10RRR),(ruleR11L,boxR11L),(ruleR11R,boxR11R),(ruleR12L,boxR12L),(ruleR12R,boxR12R),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((256,13016,3,0),boxR00),((256,13081,5,0),boxR01),((256,13081,13,0),boxR02),((256,13081,15,0),boxR03),((256,13082,5,0),boxR04),((256,13082,9,0),boxR05),((256,13082,10,0),boxR06),((256,13082,11,0),boxR07),((256,13082,13,0),boxR08),((256,13082,16,0),boxR09),((256,13085,9,0),boxR10),((256,13085,10,0),boxR11),((256,13085,11,0),boxR12),((256,13097,0,0),boxR13),((256,13097,1,0),boxR14),((256,13097,2,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 256 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 256 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (256,13016,3,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit
theorem geometryR01RLLLL : EfficientHigh.check ruleR01RLLLL boxR01RLLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01RLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLLL boxR01RLLLL).symm.trans geometryR01RLLLL) hit
theorem geometryR01RLLLRL : EfficientHigh.check ruleR01RLLLRL boxR01RLLLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01RLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLLRL boxR01RLLLRL).symm.trans geometryR01RLLLRL) hit
theorem geometryR01RLLLRR : EfficientHigh.check ruleR01RLLLRR boxR01RLLLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01RLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLLRR boxR01RLLLRR).symm.trans geometryR01RLLLRR) hit
theorem areaR01RLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLLLR 1 hit with left | right
  · exact areaR01RLLLRL p w left
  · exact areaR01RLLLRR p w right
theorem areaR01RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLLL 1 hit with left | right
  · exact areaR01RLLLL p w left
  · exact areaR01RLLLR p w right
theorem geometryR01RLLR : EfficientHigh.check ruleR01RLLR boxR01RLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLR boxR01RLLR).symm.trans geometryR01RLLR) hit
theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLL 8 hit with left | right
  · exact areaR01RLLL p w left
  · exact areaR01RLLR p w right
theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 5 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right
theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (256,13081,5,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : stationaryView.lookup (256,13081,13,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit
theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit
theorem geometryR03RLRL : EfficientHigh.check ruleR03RLRL boxR03RLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR03RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRL boxR03RLRL).symm.trans geometryR03RLRL) hit
theorem geometryR03RLRR : EfficientHigh.check ruleR03RLRR boxR03RLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR03RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRR boxR03RLRR).symm.trans geometryR03RLRR) hit
theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLR 0 hit with left | right
  · exact areaR03RLRL p w left
  · exact areaR03RLRR p w right
theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right
theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : stationaryView.lookup (256,13081,15,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (256,13082,5,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (256,13082,9,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (256,13082,10,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (256,13082,11,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (256,13082,13,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (256,13082,16,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit
theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit
theorem geometryR10RRLL : EfficientHigh.check ruleR10RRLL boxR10RRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR10RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLL boxR10RRLL).symm.trans geometryR10RRLL) hit
theorem geometryR10RRLR : EfficientHigh.check ruleR10RRLR boxR10RRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR10RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLR boxR10RRLR).symm.trans geometryR10RRLR) hit
theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRL 0 hit with left | right
  · exact areaR10RRLL p w left
  · exact areaR10RRLR p w right
theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit
theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 5 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right
theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 1 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right
theorem source_R10 : stationaryView.lookup (256,13085,9,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit
theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := CloudMiddle.rule_of_checkRules batchRulesOK 27 rfl
theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right
theorem source_R11 : stationaryView.lookup (256,13085,10,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := CloudMiddle.rule_of_checkRules batchRulesOK 28 rfl
theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit
theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := CloudMiddle.rule_of_checkRules batchRulesOK 29 rfl
theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right
theorem source_R12 : stationaryView.lookup (256,13085,11,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 30 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (256,13097,0,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 31 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (256,13097,1,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 32 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (256,13097,2,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0256B008
